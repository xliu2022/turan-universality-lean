# Reproducing this checkpoint

The checked mathematical development is the V5 continuation. The original
V4 proof files are preserved byte for byte; the default entire-library build,
Palomar comparator and independent kernel-export replay are not claimed here.
The strengthened Theorem 1.3 remains incomplete.

Use the included Git history bundle to obtain the baseline commit required by
the preservation checker. The plain source tree suffices for Lean builds but
does not by itself contain Git history. Install the pinned toolchain and obtain
the dependencies recorded in `lake-manifest.json` before running these commands
from the repository root:

```sh
python3 docs/verification/v5-causal-cylinder-2026-12-10/prepare-audit.py selftest
python3 docs/verification/v5-causal-cylinder-2026-12-10/prepare-audit.py generate
lake build TuranUniversality.StructuralThree TuranUniversality.StructuralSuspension TuranUniversality.RegistryStructuralV5Statement > docs/verification/v5-causal-cylinder-2026-12-10/build.log 2>&1
lake env lean V5ThreeAxioms.lean > docs/verification/v5-causal-cylinder-2026-12-10/three-axioms.log 2>&1
lake env lean V5StructuralAxioms.lean > docs/verification/v5-causal-cylinder-2026-12-10/suspension-axioms.log 2>&1
lake env lean V5TargetAxioms.lean > docs/verification/v5-causal-cylinder-2026-12-10/target-axioms.log 2>&1
python3 scripts/check-lean-sources.py > docs/verification/v5-causal-cylinder-2026-12-10/source-policy.log
python3 docs/verification/v5-causal-cylinder-2026-12-10/check-release.py
```

Check each command's exit status before proceeding. The final checker requires
one successful build record, exact source and driver hashes, every inventoried
public declaration exactly once, only the allowed standard axioms, baseline
source preservation, the pinned actual Lean binary, and clean tracked package
sources at their exact recorded revisions. It also checks that the three build
targets' local import closures cover all 307 inventoried proof/target modules.

`verification.json` records the actual result. Source and inventory sizes are
verification data, not a measure of the remaining mathematical work. In
particular, checking the axioms of a target definition does not prove that target.
