#!/usr/bin/env python3
"""Build the project, check the declared audit list and replay its modules."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

os.chdir(Path(__file__).resolve().parents[1])
allowed = {"propext", "Classical.choice", "Quot.sound"}

def require(ok, reason):
    if not ok:
        raise SystemExit(reason)

def run(*args):
    print("+", *args, flush=True)
    result = subprocess.run(args, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode or re.search(r"(?:warning|error):", result.stdout, re.I):
        sys.exit(result.stdout + f"\nCommand failed or generated a diagnostic: {args}")
    return result.stdout.strip()

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

modules = sorted(Path("RelayGR").glob("*.lean"))
inputs = sorted(modules + [Path(x) for x in [
    "RelayGR.lean", "Audit.lean", ".gitignore", "lake-manifest.json",
    "lakefile.toml", "lean-toolchain", "scripts/verify.py"]])
def sums():
    return "".join(f"{digest(p)}  {p.as_posix()}\n" for p in inputs)

initial = sums()
version = run("lean", "--version")
target = Path("lean-toolchain").read_text().strip().split(":v")[-1]
require("version " + target + "," in version, "Wrong Lean version")
expected = set()
for src in modules:
    # The project uses ordinary block comments without nesting.
    data = re.sub(r"/-.*?-/", "", src.read_text(), flags=re.S)
    data = re.sub(r"--[^\n]*", "", data)
    # These files follow a one-namespace-per-module convention.
    namespaces = set(re.findall(r"^namespace (\S+)", data, re.M))
    require(len(namespaces) == 1, f"Update namespace discovery for {src}")
    ns = namespaces.pop()
    names = re.findall(r"^theorem (\w+)", data, re.M)
    require(len(names) == len(re.findall(r"^\s*(?:\w+\s+)*(?:theorem|lemma)\s+", data, re.M)),
            f"Check theorem layout in {src}")
    expected.update(f"{ns}.{n}" for n in names)
for src in [*modules, Path("RelayGR.lean"), Path("Audit.lean")]:
    require(not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b", src.read_text()),
            f"Disallowed token in {src}")
audit = re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text(), re.M)
require(expected and sorted(expected) == sorted(audit), "Audit.lean does not cover the theorem list")
run("lake", "build", "RelayGR")
manifest = json.loads(Path("lake-manifest.json").read_text())
pkg = next(p for p in manifest["packages"] if p["name"] == "mathlib")
revision = run("git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD")
require(revision == pkg["rev"] and revision in Path("lakefile.toml").read_text(), "Wrong mathlib pin")
report = run("lake", "env", "lean", "Audit.lean")
checked = []
for line in report.splitlines():
    m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
    require(m, "Unexpected audit output: " + line)
    used = set(m[2].split(", ")) if m[2] else set()
    require(used <= allowed, "Unapproved axiom: " + line)
    checked.append(m[1])
require(sorted(checked) == sorted(expected), "Missing, repeated or unexpected audit result")
# Bound memory during replay on shared machines.
os.environ["LEAN_NUM_THREADS"] = "1"
replay = run("lake", "env", "leanchecker", "-v", "RelayGR")
targets = ["RelayGR"] + ["RelayGR." + p.stem for p in modules]
require(sorted(replay.splitlines()) == sorted("replaying " + t for t in targets),
        "Unexpected module replay list:\n" + replay)
require(initial == sums(), "Inputs changed during verification")
receipt = "\n".join([version, "mathlib " + revision, "lake build RelayGR  [exit 0]",
    "lake env lean Audit.lean  [exit 0]", report,
    "LEAN_NUM_THREADS=1 lake env leanchecker -v RelayGR  [exit 0]", *sorted(replay.splitlines()),
    f"PASS: {len(checked)} audited theorems, {len(targets)} project modules including the root."]) + "\n"
out = Path("verification")
out.mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=out) as tmp:
    for name, content in [("lean.log", receipt), ("SHA256SUMS", initial)]:
        p = Path(tmp, name)
        p.write_text(content)
        p.replace(out / name)
print(receipt.splitlines()[-1])
