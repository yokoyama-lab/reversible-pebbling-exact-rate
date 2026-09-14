#!/usr/bin/env python3
"""Build and audit the paper entry points. Requires Python 3 and lake on PATH."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
env = dict(os.environ)
env.pop("LEAN_PATH", None)
env.pop("LEAN_SRC_PATH", None)

for line in (ROOT / "SHA256SUMS").read_text().splitlines():
    expected, name = line.split("  ", 1)
    if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != expected:
        raise SystemExit(f"Checksum mismatch: {name}")

subprocess.run(["lake", "build"], env=env, check=True)
result = subprocess.run(["lake", "env", "lean", "Audit.lean"], env=env,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
print(result.stdout)
result.check_returncode()
expected = {
    "RevPebbling.Final.c_eq_two_rpow_kappaStar",
    "RevPebbling.KappaAttainment.exists_max",
    "RevPebbling.KappaEnclosure.kappaStar_enclosure",
    "RevPebbling.KappaEnclosure.c_decimal_bracket",
    "RevPebbling.RateTransferLow.tendsto_log_gameT_Smin",
    "RevPebbling.HalfReachQuantile.gameT_Smin",
    "RevPebbling.HalfReachDispersion.gameH_left_ge_of_dispersion",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
audits = {}
for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout):
    dependencies = {x.strip() for x in axioms.split(",") if x.strip()}
    if not dependencies <= allowed:
        raise SystemExit(f"Disallowed axioms for {name}: {dependencies - allowed}")
    audits[name] = sorted(dependencies)
if set(audits) != expected:
    raise SystemExit(f"Missing/unexpected axiom reports: {set(audits) ^ expected}")
report = {"status": "PASS", "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
          "source_commit": json.loads((ROOT / "PROVENANCE.json").read_text())["source_commit"],
          "checked_theorems": audits}
(ROOT / "verification-result.json").write_text(json.dumps(report, indent=2) + "\n")
print("PASS: checksums, build, explicit statements, and all seven axiom audits.")
