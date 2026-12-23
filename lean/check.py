"""Reproduce the local checks on the packaged Lean project using Python 3."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
EXAMPLES = ("ExamplesGroup.lean", "ExamplesVerifier.lean", "ExamplesGraph.lean")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest_files():
    manifest = ROOT / "SHA256SUMS"
    records = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        path = ROOT / name
        require(path.is_file(), f"Missing file {name}")
        require(hashlib.sha256(path.read_bytes()).hexdigest() == expected,
                f"SHA-256 mismatch in {name}")
        require(name not in records, f"Duplicate manifest entry {name}")
        records[name] = expected
    for path in [ROOT / "Proof.lean", ROOT / "PersistentTrace.lean",
                 ROOT / "Audit.lean", ROOT / "lean-toolchain", ROOT / "lakefile.toml",
                 ROOT / "lake-manifest.json", *[ROOT / f for f in EXAMPLES],
                 *(ROOT / "Proof").rglob("*.lean")]:
        require(path.relative_to(ROOT).as_posix() in records,
                f"File missing from manifest {path.name}")
    print(f"Verified {len(records)} SHA-256 digests.", flush=True)


def project_modules():
    sources = [ROOT / "Proof.lean", ROOT / "PersistentTrace.lean"]
    sources.extend(sorted((ROOT / "Proof").rglob("*.lean")))
    files = {".".join(p.relative_to(ROOT).with_suffix("").parts): p for p in sources}
    imports = re.compile(r"^(?:public\s+)?import\s+([A-Za-z0-9_.]+)", re.M)
    pending, seen = ["Proof"], set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        require(name in files, f"Missing local module {name}")
        seen.add(name)
        names = imports.findall(files[name].read_text(encoding="utf-8"))
        pending.extend(m for m in names if m.startswith("Proof.") or m == "PersistentTrace")
    missing = sorted(set(files) - seen)
    require(not missing, f"Sources outside the aggregate import {missing}")
    print(f"All {len(seen)} library modules reachable from Proof.", flush=True)
    return len(seen)


def run(*args, capture=False):
    print("$ " + " ".join(args), flush=True)
    p = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE if capture else None,
                       stderr=subprocess.STDOUT, text=True)
    if capture:
        sys.stdout.write(p.stdout)
        sys.stdout.flush()
    p.check_returncode()
    return p.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hashes", action="store_true",
                        help="verify the distributed SHA-256 manifest first")
    parser.add_argument("--sources-only", action="store_true",
                        help="stop after source and optional digest checks")
    parser.add_argument("--fresh", action="store_true",
                        help="also replay the import closure from an empty environment")
    args = parser.parse_args()
    if args.sources_only and args.fresh:
        parser.error("kernel replay needs a build")
    if args.hashes:
        digest_files()
    count = project_modules()
    if args.sources_only:
        return
    run("lake", "--wfail", "build")
    result = run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean", capture=True)
    check = re.search(r"Checked (\d+) project modules, (\d+) declarations", result)
    require(check and int(check.group(1)) == count,
            "The compiled module count does not match the source graph.")
    for name in EXAMPLES:
        run("lake", "env", "lean", "-DwarningAsError=true", name)
    if args.fresh:
        run("lake", "env", "leanchecker", "--fresh", "-v", "Proof")
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
