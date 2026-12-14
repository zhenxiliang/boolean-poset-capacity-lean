#!/usr/bin/env python3
"""Independent clean replay. Only prebuilt libraries of locked third parties are reused."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FREEZE = "65a1677b04708e2616097d1c2166553767312bd435ea940f9521e8e1fbea6163"
LEAN_COMMIT = "6caaee842e9495688c1567e78c0e68dbb96942aa"


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def stage(work):
    frozen = (HERE/"CODE.sha256").read_bytes()
    require(sha(frozen) == FREEZE and frozen == (ROOT/"CODE.sha256").read_bytes(), "Wrong snapshot")
    sources, seen = {}, set()
    for row in frozen.decode().splitlines():
        digest, rel = row.split("  ")
        require(re.fullmatch(r"lean/[A-Za-z0-9._-]+", rel) and rel not in seen, rel)
        seen.add(rel)
        file = ROOT/rel
        data = file.read_bytes()
        require(not file.is_symlink() and sha(data) == digest, "Hash mismatch "+rel)
        if file.suffix == ".lean":
            (work/file.name).write_bytes(data)
            sources[file.stem] = data.decode()
    require(seen == {"lean/"+f.name for f in (ROOT/"lean").glob("*.lean")} |
            {"lean/lake-manifest.json", "lean/lakefile.toml", "lean/lean-toolchain"}, "Manifest coverage")
    require(len(sources) == 200, "Unexpected source count")
    return sources


def modpath(mod, ext):
    return Path(mod.replace(".", "/")+ext)


def git(repo, *args):
    return subprocess.check_output(["git", "--no-optional-locks", "--no-replace-objects",
                                    "-C", repo, *args])


def setup(args, work, src, record):
    lean = args.lean.absolute()
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    rev = subprocess.check_output([lean, "--githash"], text=True).strip()
    require("version 4.19.0," in version and rev == LEAN_COMMIT, version)
    record["lean"] = version
    record["commit"] = rev
    record["dependencies"] = {}
    core = Path(subprocess.check_output([lean, "--print-libdir"], text=True).strip())
    obj, base = work/"project", work/"library"
    obj.mkdir()
    base.mkdir()
    paths = [obj, base]
    lock = json.loads((ROOT/"lean/lake-manifest.json").read_text())
    require(len(lock["packages"]) == 9, "Incomplete lockfile")
    for pkg in lock["packages"]:
        name, pin = pkg["name"], pkg["rev"]
        repo = args.packages/name
        lib = (repo/".lake/build/lib/lean").resolve()
        for tree in {repo.resolve(), lib.parents[3]}:
            if tree == lib.parents[3] and not lib.is_dir() and tree != repo.resolve():
                continue
            require(git(tree, "rev-parse", "HEAD").decode().strip() == pin, "Wrong revision "+name)
            require(not git(tree, "diff", "--no-ext-diff", "--name-only", "HEAD"),
                    "Modified dependency "+name)
        record["dependencies"][name] = pin
        if name == "mathlib":
            mathlib, commit = repo, pin
            for f in (lib/"Mathlib").rglob("*.olean"):
                out = base/f.relative_to(lib)
                out.parent.mkdir(parents=True, exist_ok=True)
                out.symlink_to(f.resolve(strict=True))
        elif lib.is_dir():
            paths.append(lib)
    for folder in [*paths, core]:
        require(not any((folder/(m+".olean")).exists() or (folder/m).exists() for m in src),
                "Project module already present in search path")
    env = {"PATH": os.defpath, "HOME": str(work), "TMPDIR": str(work),
           "LEAN_PATH": os.pathsep.join(map(str, paths))}
    graph, external = {}, set()
    for m, text in src.items():
        imports = re.findall(r"^import ([\w.]+)", text, re.M)
        graph[m] = set(imports) & src.keys()
        external.update(set(imports) - src.keys())
    require(all(m.startswith("Mathlib.") or m == "Lean.Util.CollectAxioms" for m in external),
            "Unknown external import")
    require(set(graph) - set().union(*graph.values()) == {"ProofAudit"}
            and graph["ProofAudit"] == {"Capacity10"}, "Disconnected source")
    record["mathlib_supplements"] = {}
    # The library prefix is unique. Fill missing nodes from git, ignoring any project cache.
    def supplement(m):
        if m in graph or (base/modpath(m, ".olean")).is_file():
            return
        file = modpath(m, ".lean")
        data = git(mathlib, "show", commit+":"+file.as_posix())
        (work/file).parent.mkdir(parents=True, exist_ok=True)
        (work/file).write_bytes(data)
        record["mathlib_supplements"][m] = sha(data)
        text = re.sub(r"/-.*?-/", "", data.decode(), flags=re.S)
        imports = set(re.findall(r"^import (Mathlib[.][\w.]+)", text, re.M))
        graph[m] = imports
        for dep in imports:
            supplement(dep)
    for m in sorted(external):
        if m.startswith("Mathlib."):
            supplement(m)
    for m in graph:
        if m in src:
            graph[m].update(dep for dep in re.findall(r"^import ([\w.]+)", src[m], re.M)
                            if dep in graph)
        graph[m].intersection_update(graph.keys())
    print(version, len(graph), "build nodes", flush=True)
    return lean, env, graph


def build(args, work, src, record):
    lean, env, graph = setup(args, work, src, record)
    pending = set(graph)
    order = []
    while pending:
        batch = sorted(m for m in pending if graph[m].isdisjoint(pending))
        require(batch, "Cycle")
        order.extend(batch)
        pending.difference_update(batch)
    priority = dict.fromkeys(graph, 0)
    for m in reversed(order):
        for d in graph[m]:
            priority[d] = max(priority[d], 1 + priority[m])
    def run(m):
        file = modpath(m, ".lean")
        dst = work/("project" if m in src else "library")/modpath(m, ".olean")
        dst.parent.mkdir(exist_ok=True, parents=True)
        require(not dst.exists(), "Pre-existing output "+m)
        result = subprocess.run([lean, "-s65536", "-j1", "-o", dst, file], cwd=work, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf8")
        require(result.returncode == 0 and dst.is_file(), m+" failed\n"+result.stdout)
        return result.stdout
    logs, running = {}, {}
    pending = set(graph)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            ready = sorted((m for m in pending if graph[m] <= logs.keys()),
                           key=lambda m: (-priority[m], m))
            for m in ready[:args.jobs - len(running)]:
                pending.remove(m)
                running[pool.submit(run, m)] = m
            require(running, "No progress")
            for job in wait(running, return_when=FIRST_COMPLETED)[0]:
                m = running.pop(job)
                logs[m] = job.result()
                print(len(logs), m, flush=True)
                if "warning:" in logs[m]:
                    print(logs[m], flush=True)
    require(set(f.stem for f in (work/"project").glob("*.olean")) == set(src), "Missing outputs")
    require(all((work/(m+".lean")).read_bytes() == text.encode() for m, text in src.items()),
            "Changed staged source")
    record["order"] = [m for m in order if m in src]
    record["logs"] = logs
    record["dependencies_project"] = {m: sorted(graph[m] & src.keys()) for m in src}
    return env


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", type=Path, required=True, help="Lean 4.19.0 binary")
    cli.add_argument("--packages", type=Path, default=ROOT/"lean/.lake/packages")
    cli.add_argument("--jobs", type=int, default=3)
    cli.add_argument("--output", type=Path, required=True, help="New directory to hold replay results")
    args = cli.parse_args()
    require(args.jobs > 0, "Use positive job count")
    args.output.mkdir()
    work = args.output.resolve()/"work"
    work.mkdir()
    record = {"snapshot": FREEZE}
    src = stage(work)
    build(args, work, src, record)
    (args.output/"replay.json").write_text(json.dumps(record, sort_keys=True, indent=2)+"\n")


if __name__ == "__main__":
    main()
