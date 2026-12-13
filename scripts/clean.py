#!/usr/bin/env python3
"""Build and verify a committed revision in a fresh local clone."""
from argparse import ArgumentParser
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from catalog import ROOT, require, setup


def command(directory, *args, capture=False):
    if not capture:
        print("+", *args, flush=True)
    result = subprocess.run(args, cwd=directory, check=True, text=True,
                            stdout=subprocess.PIPE if capture else None)
    if capture:
        return result.stdout.strip()


def git(directory, *args):
    return command(directory, "git", *args, capture=True)


def clean(directory):
    status = git(directory, "status", "--porcelain=v1", "--untracked-files=all")
    require(not status, f"Expected a clean working tree in {directory}\n{status[:1500]}")


def packages(project):
    manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf8"))
    require(manifest["packagesDir"] == ".lake/packages", "Unexpected package directory.")
    for pkg in manifest["packages"]:
        name = pkg["name"]
        require(pkg["type"] == "git" and name.isidentifier(), f"Unsupported package {name}")
        yield name, pkg["rev"], pkg["url"]


def local_dependencies(project, sources, builds):
    """Copy only external package repositories and their optional build caches."""
    root = project / ".lake/packages"
    root.mkdir(parents=True, exist_ok=False)
    for name, revision, url in packages(project):
        src = sources / name
        dst = root / name
        require(git(src, "rev-parse", "HEAD") == revision, f"Wrong cached revision for {name}")
        # Partial dependency mirrors can omit old trees or tags. Each pin
        # is enough to reconstruct a complete, independent source tree.
        dst.mkdir()
        command(dst, "git", "init", "--quiet")
        command(dst, "git", "fetch", "--quiet", "--no-tags", "--depth=1", src, revision)
        command(dst, "git", "checkout", "--quiet", "--detach", revision)
        command(dst, "git", "fsck", "--full", "--no-dangling")
        command(dst, "git", "remote", "add", "origin", url)
        require(not (dst / ".git/objects/info/alternates").exists(), f"Shared store for {name}")
        cached = builds / name / "build" if builds else src / ".lake/build"
        if cached.is_dir():
            print(f"Copying {name} build cache.", flush=True)
            shutil.copytree(cached, dst / ".lake/build")
        clean(dst)


def verify(directory, args):
    require(not (directory / ".lake").exists(), "The clone already has a Lake directory.")
    if args.packages:
        local_dependencies(directory, args.packages, args.package_builds)
    else:
        command(directory, "lake", "exe", "cache", "get")
    for name, revision, _ in packages(directory):
        path = directory / ".lake/packages" / name
        require(git(path, "rev-parse", "HEAD") == revision, f"Revision mismatch for {name}")
        print("Pinned", name, revision, flush=True)
    require(not (directory / ".lake/build/lib/lean/ShortGCD").exists(),
            "Unexpected project build products before verification.")
    clean(directory)
    command(directory, "./scripts/check.sh", *(["--exact-pdf"] if args.exact_pdf else []))
    if args.replay:
        command(directory, "./scripts/replay.sh", "--jobs", str(args.jobs))
    clean(directory)


def main():
    setup()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, metavar="DIR",
                        help="use a local .lake/packages directory at the pinned revisions")
    parser.add_argument("--package-builds", type=Path, metavar="DIR",
                        help="use DIR/NAME/build as each external package cache")
    parser.add_argument("--exact-pdf", action="store_true", help="require byte-identical PDFs")
    parser.add_argument("--replay", action="store_true", help="also run all proof replays")
    parser.add_argument("--jobs", type=int, default=3, help="number of con-ron workers")
    args = parser.parse_args()
    require(args.jobs > 0, "Use a positive number of workers.")
    require(args.packages or not args.package_builds, "--package-builds needs --packages.")
    if args.packages:
        args.packages = args.packages.resolve(strict=True)
    if args.package_builds:
        args.package_builds = args.package_builds.resolve(strict=True)
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME", "LAKE_PACKAGES_DIR"):
        os.environ.pop(name, None)
    clean(ROOT)
    revision = git(ROOT, "rev-parse", "HEAD")
    print("Checking", revision, flush=True)
    with TemporaryDirectory(prefix="remainder-clean-") as td:
        project = Path(td) / "remainder-complexity"
        command(ROOT, "git", "clone", "--quiet", "--no-local", "--no-checkout", ROOT, project)
        command(project, "git", "checkout", "--quiet", "--detach", revision)
        command(project, "git", "remote", "remove", "origin")
        require(git(project, "rev-parse", "HEAD") == revision, "Wrong project commit.")
        require(not (project / ".git/objects/info/alternates").exists(), "Shared project objects.")
        clean(project)
        verify(project, args)
    print(f"Clean checkout verified at {revision}.")


if __name__ == "__main__":
    main()
