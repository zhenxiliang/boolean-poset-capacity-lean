#!/usr/bin/env python3
"""Cross-check the two replays, source manifest, module tables and complete Lean output."""
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import sys
import unicodedata
from rebuild import FREEZE, ROOT, HERE, LEAN_COMMIT, sha, require

ALLOWED = {"Classical.choice","propext","Quot.sound"}
SUSPICIOUS = re.compile(
    r"\b(?:axiom|axiomsOf|admit|sorry|sorryAx|mkSorry|mkSyntheticSorry|postulate|native_decide|"
    r"ofReduceBool|ofReduceNat|unsafe|partial|opaque|extern|implemented_by|unsafeCast|"
    r"macro|macro_rules|syntax|initialize|builtin_initialize|elab|elab_rules|meta|run_tac|"
    r"run_elab|by_elab|evalExpr|addDecl|addDeclCore|addDeclWithoutChecking|setEnv|modifyEnv|"
    r"skipKernelTC|trustCompiler|include_str|loadPlugin)\b|\+native\b|#(?:eval|exit|guard_msgs)\b")


def check(folder):
    manifest = (ROOT/"CODE.sha256").read_bytes()
    require(sha(manifest) == FREEZE and manifest == (HERE/"CODE.sha256").read_bytes(), "Snapshot")
    for line in manifest.decode().splitlines():
        digest, rel = line.split("  ")
        require(sha((ROOT/rel).read_bytes()) == digest, rel)
    src = {f.stem:f.read_text() for f in (ROOT/"lean").glob("*.lean")}
    data = json.loads((folder/"replay.json").read_text())
    require(data["commit"] == LEAN_COMMIT and data["snapshot"] == FREEZE, "Wrong inputs")
    require(len(src) == len(data["order"]) == 200 and set(src) == set(data["order"]), "Sources")
    require(set(data["logs"]) == set(src) | set(data["mathlib_supplements"]), "Build logs")
    require(all(not data["logs"][m] for m in data["mathlib_supplements"]), "Supplement diagnostics")
    roots = (ROOT/"lean/lakefile.toml").read_text().split("roots = [")[1]
    require(sorted(re.findall(r'"(\w+)"',roots)) == sorted(src), "Lake roots")
    require(sorted(re.findall(r"^  `(\w+),?$",src["ProofAudit"],re.M)) ==
            sorted(set(src) - {"ProofAudit"}), "Audit module list")

    replay = (folder/"Replay.txt").read_text()
    kernel = (folder/"KernelAudit.txt").read_text()
    for log in [kernel,replay,*data["logs"].values()]:
        require(not re.search(r"PANIC|error:|warning:|uncaught exception|runtimeDependency",log),
                "Unexpected diagnostic")
    require(replay.endswith("PASS\n") and kernel.endswith("PASS\n"), "Unfinished replay")
    items = defaultdict(list)
    for line in kernel.splitlines():
        items[line.split()[0]].append(line.split()[1:])
    imports = defaultdict(list)
    for m,dep,rt in items["import"]:
        require(rt == "false", "Runtime import")
        imports[m].append(dep)
    flags = Counter()
    prints = []
    for mod, s in src.items():
        require(not any(unicodedata.category(c) in {"Cf","Cc"} and c not in "\r\n\t" for c in s),
                "Control character "+mod)
        # Scan the entire text including comments, except the audit's diagnostic string.
        scan = s.replace("Unexpected local axiom {ci.name}","") if mod == "ProofAudit" else s
        require(not SUSPICIOUS.search(scan), "Review "+mod+" "+str(SUSPICIOUS.search(scan)))
        for opt in re.findall(r"\bset_option (.*)$",s,re.M):
            require(re.fullmatch(r"(maxHeartbeats|maxRecDepth|exponentiation.threshold) [1-9]\d*( in)?",
                                 opt), "Option "+opt)
            flags[opt.split()[0]] += 1
        flags["decide_kernel"] += s.count("decide +kernel")
        require(s.count("run_cmd") == int(mod == "ProofAudit"), mod)
        declared = re.findall(r"^import ([\w.]+)$",s,re.M)
        require(imports[mod] == ["Init",*declared], "Actual imports differ "+mod)
        require(sorted(set(declared) & src.keys()) == data["dependencies_project"][mod], mod)
        if mod == "ProofAudit":
            continue
        expect = re.findall(r"^#print axioms (.+)$",s,re.M)
        got = data["logs"][mod].splitlines()
        require(len(expect) == len(got), "Message count "+mod)
        for name, msg in zip(expect,got):
            match = re.fullmatch(r"'(.+)' depends on axioms: \[(.*)\]",msg)
            require(match is not None, msg)
            actual, deps = match.groups()
            require(actual == name or actual.endswith("."+name), msg)
            require(set(deps.split(", ")) <= ALLOWED, msg)
            prints.append((actual, deps))
    seen = {"Capacity10"}
    for m in reversed(data["order"]):
        if m in seen:
            seen.update(data["dependencies_project"][m])
    require(seen == set(src) - {"ProofAudit"}, "Disconnected module")

    cross = {m:(int(s),int(t)) for m,s,t in re.findall(
        r"^Replayed (\w+) (\d+) safe (\d+) theorems$",replay,re.M)}
    table = {m:(int(size)-int(runtime),int(thm)) for m,size,thm,runtime,_ in items["module"]}
    require(set(table) == set(src) and cross == {m:table[m] for m in seen}, "Replay mismatch")
    count = sum(t for _,t in cross.values())
    require(data["logs"]["ProofAudit"].startswith(f"Checked {len(seen)} source modules and {count} theorem entries"),
            "ProofAudit theorem count")
    require(len(data["logs"]["ProofAudit"].splitlines()) == 9, "ProofAudit output")
    direct = re.findall(r"^#print axioms (.+)$",src["Capacity10"],re.M)
    closures = {}
    for label, initial, size, unsafe, *ax in items["closure"]:
        require(unsafe == "0" and set(" ".join(ax)[2:-1].split(", ")) == ALLOWED, label)
        closures[label] = int(size)
    require(set(closures) == {"allTheorems","allSafeDeclarations",*direct}, "Entry points")
    require(items["replay"] == [[str(closures["allSafeDeclarations"]),"0"]], "Kernel baseline")
    require(len(items["PASS"]) == 6, "Control results")
    unique = {n for n, in items["theorem"]}
    require(len(unique) + len(items["duplicate"]) == count, "Duplicate count")
    runtime = items["runtime"]
    result = dict(freeze=FREEZE, project_modules=len(src), supplements=len(data["mathlib_supplements"]),
                  project_imports=sum(map(len,data["dependencies_project"].values())),
                  external_modules=len(items["external"]), diagnostics=0, options=dict(flags),
                  print_count=len(prints), print_names=len({k for k,_ in prints}),
                  print_sets=dict(Counter(v for _,v in prints)), theorem_entries=count,
                  theorem_names=len(unique), private_theorems=sum(n.startswith("_private.") for n in unique),
                  math_safe=sum(v[0] for v in cross.values()), safe_with_audit=sum(v[0] for v in table.values()),
                  duplicate_entries=len(items["duplicate"]), runtime_with_audit=len(runtime),
                  math_runtime=sum(m!="ProofAudit" for m,*_ in runtime),
                  unsafe_axioms=sum(row[-1]=="true" for row in runtime),
                  partial=[row[1] for row in runtime if row[2]=="true"],
                  closures=closures, empty_kernel_replayed=int(items["replay"][0][0]))
    print(json.dumps(result,indent=2))


if __name__ == "__main__":
    check(Path(sys.argv[1]) if len(sys.argv)>1 else HERE)
