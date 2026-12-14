#!/usr/bin/env python3
"""Offline integrity/finite checks. Add --lean for an empty-project rebuild."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parent
CODE = ROOT / "lean"
AX = {"propext", "Classical.choice", "Quot.sound"}
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
PATTERN = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")


def check(ok, msg):
    if not ok:
        raise SystemExit(msg)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def contents():
    entries = (ROOT / "SHA256SUMS").read_text(encoding="utf8").splitlines()
    for s in entries:
        val, name = s.split("  ", 1)
        path = (ROOT / name).resolve()
        require(ROOT in path.parents, f"invalid path: {name}")
        require(sha256(path.read_bytes()).hexdigest() == val, f"mismatch: {name}")
        if path.suffix == ".md":
            body = path.read_text(encoding="utf8")
            for target in re.findall(r"\]\(([^)\s]+)\)", body):
                if target.startswith(("https://", "http://", "#")):
                    continue
                p = (path.parent / target.split("#")[0]).resolve()
                require(ROOT in p.parents and p.is_file(), f"link: {name} -> {target}")
    code = {x.split("  ",1)[1] for x in (ROOT/"CODE.sha256").read_text().splitlines()}
    require(code == {str(f.relative_to(ROOT)) for f in CODE.iterdir() if f.is_file() and not f.name.startswith(".")}, "unexpected file or missing proof")
    for s in (ROOT/"CODE.sha256").read_text().splitlines():
        require(s in entries, f"source mismatch {s}")
    print(f"OK checksums and relative links ({len(entries)} files)", flush=True)


def replay():
    for test in ["long_chains", "rank"]:
        out = subprocess.check_output([sys.executable, "-I", "-B", f"checks/{test}.py"],
                                      text=True, cwd=ROOT)
        ref = (ROOT / "records" / f"{test}.log").read_text(encoding="utf8")
        require(out.splitlines() == ref.splitlines(), f"record mismatch: {test}")
        print("OK", test, flush=True)


def graph():
    src = {p.stem: p.read_text(encoding="utf8") for p in CODE.glob("*.lean")}
    imports, names = {}, {}
    for name, s in sorted(src.items()):
        deps = re.findall(r'^import ([\w.]+)', s, re.M)
        ours = {key for key in deps if key in src}
        check(all(key in ours or key.startswith("Mathlib.") or
                  key == "Lean.Util.CollectAxioms" for key in deps), "Unknown import "+name)
        imports[name] = ours
        names[name] = re.findall(r'^#print axioms ([\w.\']+)$', s, re.M)
        # A supplementary lexical check. ProofAudit.lean examines the actual proof terms.
        if name != "ProofAudit":
            code = re.sub(r"/-.*?-/|--[^\n]*", "", s, flags=re.S)
            check(not re.search(r'\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|extern|'
                                r'implemented_by|skipKernelTC|run_cmd|run_elab)\b', code),
                  "Review unexpected source marker in "+name)
    check(set(src) - set().union(*imports.values()) == {"ProofAudit"}, "Isolated modules")
    check(imports["ProofAudit"] == {"Capacity10"}, "Unexpected audit root")
    done, order = set(), []
    while len(done) < len(src):
        ready = sorted(k for k, v in imports.items() if k not in done and v <= done)
        check(ready, "Import cycle")
        order.extend(ready)
        done.update(ready)
    return imports, names, order


def axiom_list(names, logs):
    lines = []
    for mod in sorted(names):
        found = []
        for line in logs[mod].splitlines():
            m = PATTERN.fullmatch(line)
            if not m:
                continue
            check(set(m[2].split(", ")) <= AX, "Unexpected axiom set "+line)
            found.append(m[1])
            lines.append(line)
        check(len(found) == len(names[mod]), "Missing axiom checks in "+mod)
        for decl, actual in zip(names[mod], found):
            check(actual == decl or actual.endswith("."+decl), f"{decl} != {actual}")
    return lines



def toolchain():
    def out(cmd):
        return subprocess.check_output(cmd, cwd=CODE, text=True).strip()
    lean = Path(out(["lake", "env", "lean", "--print-prefix"])) / "bin/lean"
    lock = json.loads((CODE/"lake-manifest.json").read_text())
    pins = {q["name"]:q["rev"] for q in lock["packages"]}
    require(len(pins)==9 and pins.get("mathlib")==MATHLIB, "Dependency lock changed")
    return lean


def interfaces(binary, env, work):
    files = list((ROOT/"checks").glob("*.lean"))
    for sub in ["main","extensions"]:
        files.extend((ROOT/"reviews"/sub).glob("*.lean"))
    supplement = ROOT/"reviews/extensions/Supplement.lean.inc"
    if supplement.exists():
        files.append(supplement)
    for path in sorted(files):
        body = path.read_text(encoding="utf8")
        file = path.name
        if path == supplement:
            file = "Supplement.lean"
            body = "import ExactTable\nimport SharpLog\n" + body
        tokens = re.sub(r"/-.*?-/|--[^\n]*", "", body, flags=re.S)
        require(not re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|extern|"
                              r"implemented_by|skipKernelTC|run_cmd|run_elab)\b", tokens),
                "unexpected proof marker: " + file)
        # Verify external interfaces after the core is complete. They are not
        # inputs to any project proof. Keep their input names for relative imports.
        name = work / file
        require(not name.exists(), "ambiguous test source "+path.name)
        name.write_text(body, encoding="utf8")
        job = subprocess.run([binary,"-s65536","-j1","-o",work/"project"/(name.stem+".olean"),
                              name.name],env=env,cwd=work,stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT,encoding="utf8")
        require(job.returncode==0 and "sorryAx" not in job.stdout and "error:" not in job.stdout,
                path.name+"\n"+job.stdout)
        reports = [l for l in job.stdout.splitlines() if PATTERN.fullmatch(l)]
        require(len(reports) == len(re.findall(r"^#print axioms ",body,re.M)), "missing report "+file)
        for line in reports:
            require(set(PATTERN.fullmatch(line)[2].split(", "))<=AX, line)
        print("PASS",path.relative_to(ROOT),len(reports),"axiom reports",flush=True)


def run():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", action="store_true", help="rebuild all project proofs and check external interfaces")
    cli.add_argument("--kernel", action="store_true", help="also replay proof terms (implies --lean)")
    cli.add_argument("--jobs", type=int, default=2)
    cli.add_argument("--quick", action="store_true", help="skip Python enumerations")
    args = cli.parse_args()
    check(1 <= args.jobs, "need at least one worker")
    contents()
    src, names, order = graph()
    reference = (ROOT/"records/modules.txt").read_text().splitlines()
    check(order == reference and len(src)==200, "different module set")
    print(f"OK graph of {len(src)} modules",flush=True)
    if not args.quick:
        replay()
    if not (args.lean or args.kernel):
        return
    binary = toolchain()
    sys.dont_write_bytecode = True
    sys.path.insert(0,str(ROOT/"reviews/fresh"))
    import rebuild
    with tempfile.TemporaryDirectory(prefix="capacity-") as t:
        out = Path(t)
        work = out/"work"
        work.mkdir()
        params = SimpleNamespace(lean=binary, packages=CODE/".lake/packages",
                                 output=out,jobs=args.jobs,only=None)
        snapshot = rebuild.stage(work)
        data = {"snapshot":rebuild.FREEZE}
        env = rebuild.build(params,work,snapshot,data)
        logs = data["logs"]
        ax = axiom_list(names,logs)
        check(ax == (ROOT/"records/axioms.log").read_text().splitlines(), "different axiom report")
        report = logs["ProofAudit"].strip()
        check(report == (ROOT/"records/audit.log").read_text().strip(), "different dependency audit")
        print(report,flush=True)
        print(f"OK {len(src)} project modules, {len(ax)} named axiom checks",flush=True)
        interfaces(binary,env,work)
        if args.kernel:
            import run_checks
            (out/"replay.json").write_text(json.dumps(data,sort_keys=True))
            run_checks.run(params)

if __name__=="__main__":
    run()
