#!/usr/bin/env python3
"""Apply the Lean 4.36 port only to the pinned Gromov sources.

Run after Lake has materialized the packages. No network or shell execution.
By default operates exclusively in .lake/packages/gromov. The --source option
also permits testing against an unpacked archive of the same commit.
"""
import argparse
import hashlib
import json
from pathlib import Path
from tempfile import NamedTemporaryFile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
PIN = "8db79f13cf211b570e3116301d91379fbc01cf3e"


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def prepare(directory: Path, check: bool) -> None:
    manifest = json.loads((HERE / "gromov-4.36.json").read_text(encoding="utf-8"))
    if manifest["revision"] != PIN:
        raise SystemExit("Unexpected compatibility file revision")
    if not directory.is_dir():
        raise SystemExit(f"Missing {directory}. Run 'lake exe cache get' first.")
    root = directory.resolve()
    changes = {}
    for rel, item in manifest["files"].items():
        path = root / rel
        if root not in path.resolve().parents or path.is_symlink() or not path.is_file():
            raise SystemExit(f"Missing or unsafe input file: {rel}")
        data = path.read_bytes()
        if digest(data) == item["result"]:
            continue
        if digest(data) != item["original"]:
            raise SystemExit(f"Unexpected contents in {rel}. No changes have been made.")
        lines = data.decode("utf-8").splitlines(keepends=True)
        # Zero-based half-open intervals refer to the original file.
        for start, end, new in reversed(item["edits"]):
            lines[start:end] = [new]
        result = "".join(lines).encode("utf-8")
        if digest(result) != item["result"]:
            raise SystemExit(f"Patch verification failed for {rel}")
        changes[path] = result
    if check and changes:
        raise SystemExit(f"{len(changes)} files still need patching. Run without --check.")
    for path, result in changes.items():
        with NamedTemporaryFile(dir=path.parent, delete=False) as fd:
            tmp = Path(fd.name)
            fd.write(result)
        tmp.chmod(path.stat().st_mode & 0o777)
        tmp.replace(path)
    print(f"Verified {len(manifest['files'])} files at {PIN}. Updated {len(changes)} files.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=PROJECT / ".lake/packages/gromov")
    parser.add_argument("--check", action="store_true", help="Require an already prepared tree")
    args = parser.parse_args()
    prepare(args.source, args.check)
