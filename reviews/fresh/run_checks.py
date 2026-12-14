#!/usr/bin/env python3
"""Run both independent review passes on a completed clean build."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

from rebuild import ROOT, HERE, FREEZE, LEAN_COMMIT, require, git, modpath, sha


def run(args):
    out = args.output.resolve()
    data = json.loads((out/"replay.json").read_text())
    work = out/"work"
    lean = args.lean.absolute()
    require(subprocess.check_output([lean,"--githash"], text=True).strip() == LEAN_COMMIT,
            "Lean version changed")
    require(data["snapshot"] == sha((ROOT/"CODE.sha256").read_bytes()) == FREEZE, "Changed manifest")
    for row in (ROOT/"CODE.sha256").read_text().splitlines():
        digest, file = row.split("  ")
        path = Path(file)
        if path.suffix == ".lean":
            require(sha((work/path.name).read_bytes()) == digest, "Changed source "+file)
    for m, digest in data["mathlib_supplements"].items():
        require(sha((work/modpath(m, ".lean")).read_bytes()) == digest, "Changed supplement "+m)
    paths = [work/"library"]
    for pkg in json.loads((ROOT/"lean/lake-manifest.json").read_text())["packages"]:
        name = pkg["name"]
        repo = args.packages/name
        lib = (repo/".lake/build/lib/lean").resolve()
        require(git(repo,"rev-parse","HEAD").decode().strip() == data["dependencies"][name],
                "Wrong dependency "+name)
        if name != "mathlib" and lib.is_dir():
            paths.append(lib)
    order = data["order"]
    require(len(order) == 200 and set(order) == {p.stem for p in (ROOT/"lean").glob("*.lean")}
            and order[-2:] == ["Capacity10","ProofAudit"], "Project set")
    for name, mods, libs in [("Replay",order[:-1],paths), ("KernelAudit",order,[work/"project",*paths])]:
        if args.only and args.only != name:
            continue
        source = name+".lean"
        (work/source).write_bytes((HERE/source).read_bytes())
        env = {"PATH": os.defpath, "HOME": str(work), "TMPDIR": str(work),
               "LEAN_PATH": os.pathsep.join(map(str,libs))}
        log = out/(name+".txt")
        with log.open("w") as stream:
            proc = subprocess.run([lean,"-j1","-s65536","--run",source,*mods],cwd=work,env=env,
                                  stdout=stream,stderr=subprocess.STDOUT)
        text = log.read_text()
        require(proc.returncode == 0 and text.endswith("PASS\n") and not
                re.search(r"PANIC|error:|warning:|uncaught exception",text), "Inspect "+log.name)
        print(name, "PASS", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--packages", type=Path, default=ROOT/"lean/.lake/packages")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--only", choices=["Replay","KernelAudit"])
    run(parser.parse_args())
