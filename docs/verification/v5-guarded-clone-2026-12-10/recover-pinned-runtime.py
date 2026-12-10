#!/usr/bin/env python3
"""Recover the project's exact Lean release, package revisions, and relevant cache.

No project source, Lake manifest, or toolchain file is changed. Existing package
checkouts are retained only if HEAD already equals the pinned revision. Downloads
use official GitHub release and repository endpoints. Run with Python 3.11+.

Example:
    python3 recover-pinned-runtime.py /absolute/path/to/turan-v5

The runtime directory defaults to a sibling named ``runtime``. This script needs
git, tar, zstd, and network access. It fetches only Mathlib roots actually imported
by the two project modules listed below, not the whole Mathlib umbrella.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import pathlib
import re
import subprocess
import urllib.request

VERSION = "4.35.0-rc2"
ARCHIVE = f"lean-{VERSION}-linux.tar.zst"
EXPECTED_SHA256 = "b67d0e0ba959fc74e186f1b44aebca32d6ecb6a28f8e9a029fc4e9f73398a049"
EXPECTED_BYTES = 595391556
TARGETS = [
    "TuranUniversality.StructuralThree",
    "TuranUniversality.StructuralSuspension",
]


def sha256(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while chunk := f.read(8 * 1024 * 1024):
            h.update(chunk)
    return h.hexdigest()


def git(package: pathlib.Path, *args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=package, text=True).strip()


def fetch_package(base: pathlib.Path, pkg: dict) -> dict:
    path = base / pkg["name"]
    if path.exists():
        actual = git(path, "rev-parse", "HEAD")
        if actual != pkg["rev"]:
            raise RuntimeError(f"Existing {path} has an unexpected revision; retained unchanged")
    else:
        path.mkdir()
        subprocess.run(["git", "init", "-q"], cwd=path, check=True)
        subprocess.run(["git", "remote", "add", "origin", pkg["url"]], cwd=path, check=True)
        subprocess.run(["git", "fetch", "--depth=1", "origin", pkg["rev"]], cwd=path, check=True)
        subprocess.run(["git", "checkout", "-q", "--detach", "FETCH_HEAD"], cwd=path, check=True)
        actual = git(path, "rev-parse", "HEAD")
    if actual != pkg["rev"]:
        raise RuntimeError(f"Revision verification failed for {pkg['name']}")
    return {"name": pkg["name"], "revision": actual}


def cache_roots(repo: pathlib.Path) -> list[str]:
    seen: set[str] = set()
    external: set[str] = set()

    def visit(module: str) -> None:
        if module in seen:
            return
        seen.add(module)
        path = repo / (module.replace(".", "/") + ".lean")
        if not path.is_file():
            external.add(module)
            return
        for dep in re.findall(r"^(?:public\s+)?import\s+([\w.]+)", path.read_text(), re.M):
            visit(dep)

    for target in TARGETS:
        visit(target)
    return sorted(m for m in external if m == "Mathlib" or m.startswith("Mathlib."))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=pathlib.Path)
    parser.add_argument("--runtime", type=pathlib.Path)
    args = parser.parse_args()
    repo = args.repository.resolve()
    runtime = (args.runtime or repo.parent / "runtime").resolve()
    expected_toolchain = f"leanprover/lean4:v{VERSION}"
    if (repo / "lean-toolchain").read_text().strip() != expected_toolchain:
        raise RuntimeError("Project toolchain differs from this pinned recovery script")
    runtime.mkdir(parents=True, exist_ok=True)
    archive = runtime / ARCHIVE
    if not archive.is_file():
        partial = archive.with_suffix(archive.suffix + ".part")
        url = f"https://github.com/leanprover/lean4/releases/download/v{VERSION}/{ARCHIVE}"
        print(f"Downloading official Lean {VERSION} release", flush=True)
        with urllib.request.urlopen(url, timeout=90) as response, partial.open("wb") as output:
            while chunk := response.read(8 * 1024 * 1024):
                output.write(chunk)
        if partial.stat().st_size != EXPECTED_BYTES or sha256(partial) != EXPECTED_SHA256:
            raise RuntimeError("Downloaded Lean archive does not match the pinned official digest")
        partial.replace(archive)
    if archive.stat().st_size != EXPECTED_BYTES or sha256(archive) != EXPECTED_SHA256:
        raise RuntimeError("Existing Lean archive does not match the pinned official digest")
    installation = runtime / f"lean-{VERSION}-linux"
    if not (installation / "bin" / "lean").is_file():
        subprocess.run(["tar", "--zstd", "-xf", str(archive), "-C", str(runtime)], check=True)
    version = subprocess.check_output([str(installation / "bin" / "lean"), "--version"], text=True)
    if f"version {VERSION}," not in version:
        raise RuntimeError("Extracted compiler reports the wrong version")
    manifest = json.loads((repo / "lake-manifest.json").read_text())
    package_root = repo / manifest["packagesDir"]
    package_root.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        revisions = list(pool.map(lambda pkg: fetch_package(package_root, pkg), manifest["packages"]))
    roots = cache_roots(repo)
    environment = os.environ.copy()
    environment["PATH"] = str(installation / "bin") + os.pathsep + environment["PATH"]
    environment["LEAN_NUM_THREADS"] = "1"
    print(f"Fetching cache for {len(roots)} Mathlib root modules", flush=True)
    subprocess.run(["lake", "exe", "cache", "get", *roots], cwd=repo, env=environment, check=True)
    receipt = {"lean_version": version.strip(), "release_sha256": EXPECTED_SHA256,
               "packages": revisions, "mathlib_cache_roots": roots}
    (runtime / "pinned-runtime-recovery-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print("Pinned runtime and relevant dependency cache ready.", flush=True)
    print(f"PATH prefix: {installation / 'bin'}", flush=True)


if __name__ == "__main__":
    main()
