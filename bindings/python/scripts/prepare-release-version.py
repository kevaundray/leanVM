"""Give maturin the dry-run version, or verify that a release tag matches its Cargo source."""

import os
from pathlib import Path
import tomllib

manifest = Path(__file__).resolve().parents[2] / "Cargo.toml"
source = manifest.read_text(encoding="utf-8")
version = tomllib.loads(source)["workspace"]["package"]["version"]
expected = os.environ["RELEASE_TAG"].removeprefix("bindings-v")
if version != expected:
    if os.environ["GITHUB_REF"].startswith("refs/tags/bindings-v") or expected != "0.0.0":
        raise SystemExit(f"Python package version {version} does not match release version {expected}")
    before, package = source.split("[workspace.package]", 1)
    old = f'\nversion = "{version}"\n'
    if old not in package.split("\n[", 1)[0]:
        raise SystemExit("could not set the bindings workspace version for this dry run")
    manifest.write_text(before + "[workspace.package]" + package.replace(old, '\nversion = "0.0.0"\n', 1), encoding="utf-8")
