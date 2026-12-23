"""Replay each project module in its own process, using a specified checker.
Run after lake build, for example
    lake env python3 replay.py leanchecker-paranoid --jobs 3
The import-only Proof.lean is checked by the separate full kernel replay.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import sys


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("checker")
    p.add_argument("--jobs", type=int, default=1)
    args = p.parse_args()
    binary = shutil.which(args.checker)
    if binary is None:
        p.error("checker executable not found")
    if not os.environ.get("LEAN_PATH"):
        p.error("run inside lake env")
    root = Path(__file__).resolve().parent
    sources = [Path("PersistentTrace.lean")]
    sources += sorted(path.relative_to(root) for path in (root/"Proof").rglob("*.lean"))
    modules = [".".join(path.with_suffix("").parts) for path in sources]
    if not modules or len(modules) < 2:
        p.error("missing source modules")
    def check(module):
        result = subprocess.run(
            [binary, module], cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            text=True, env={**os.environ, "LEAN_NUM_THREADS": "1"},
        )
        return module, result.returncode, result.stdout.strip()
    failed = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for module, code, output in pool.map(check, modules):
            if code:
                failed.append(module)
            print(f"{module}  {'FAIL' if code else 'OK'}  {output}".rstrip(), flush=True)
    print(f"{len(modules)-len(failed)} of {len(modules)} modules accepted by {Path(binary).name}.")
    if failed:
        print("Failed modules", *failed, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
