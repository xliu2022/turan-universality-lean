# Source-level V5 positive private-partner bridge (UNCOMPILED)

This checkout extends `59e0fd7` with 11 Lean modules (32 source-level
`theorem` declarations) and one axiom-audit driver. It fixes the zero-monomial
private-partner bug in the guarded row-copy reduction by cleaning `J` before
randomly choosing a carrier. The score of `G ∪ J` is preserved exactly in the
finite weighted theory. It also supplies a rooted root-shadow-to-AtMostOne
bridge and exact two-root candidate-set transfer. It does **not** instantiate
all STAR/phase/causal guarded patterns and does not complete Theorem 1.3.

There is no Lean/Lake executable or cached dependency checkout in the current
runtime. Static scanning, import-path resolution and finite mathematical tests
are not Lean elaboration, kernel checking, or a Palomar certification.

Run in a project with pinned Lean 4.35.0-rc2 and pinned Mathlib
065356127b1dc0016f66b7283ce0ce2c4055aa55:

```sh
lake build TuranUniversality.StructuralThree
lake env lean V5PrivatePartnerAxioms.lean
python3 scripts/check-lean-sources.py
python3 scripts/check-v5-positive-private-partners.py
```

Fix any Lean elaboration errors before interpreting the source-level theorems
as verified. Re-run a complete declaration and axiom audit after that.
