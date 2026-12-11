# Strengthened V5 Theorem 1.3 — completed (2026-12-10)

The literal independent target `TuranUniversality.Registry.structuralV5Statement` is now proved without additional hypotheses by:

```lean
TuranUniversality.Registry.structural_v5_main_theorem
```

The public entry is [RegistryStructuralV5.lean](TuranUniversality/RegistryStructuralV5.lean). It covers every `r ≥ 3`, the fixed algebraic thresholds and fixed tests/proportions/roundings, original-vertex nonhalting edit stability, and the complete halting extremal space as two disjoint compact phase images, each homeomorphic to the whole ordinary inner extremal space, with individual coordinates `(c, 0)` and `(0, c)`.

The final aggregate build passed **4532 jobs**. All **368 newly added public declarations** were audited; only `propext`, `Classical.choice`, and `Quot.sound` occur. In particular, the public theorem has no unproved structural premise and no dependency on a statement placeholder.

See the [completion report](docs/verification/v5-complete-theorem-1-3-2026-12-10/report.zh.md), [machine-readable verification](docs/verification/v5-complete-theorem-1-3-2026-12-10/verification.json), and [semantic review](docs/new-final-audit-2026-12-10.md). Theorem 1.4 (the independence statement) is outside this completion. Existing V4 source proofs and the old submission configuration remain intact.

Reproduce the proof with the pinned toolchain and mathlib revision:

```sh
lake exe cache get
lake build TuranUniversality.RegistryStructuralV5 TuranUniversality.StructuralThree
lake env lean docs/verification/v5-complete-theorem-1-3-2026-12-10/axioms.lean
```

## Palomar configuration for V5 Theorem 1.3

The [independent Challenge](ChallengeV5.lean) states the theorem for every
uniformity at least three. Its [Solution](TuranUniversality/RegistryStructuralV5.lean)
is the module that proves it. The new result builds on
[Palomar entry 000033, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000033&version=1),
which records V4 Theorems 1.1–1.3.

| Result | Comparator configuration | Metadata |
| --- | --- | --- |
| V5 Theorem 1.3 | [palomar/v5-structural/comparator.json](palomar/v5-structural/comparator.json) | [palomar/v5-structural/formalization.yaml](palomar/v5-structural/formalization.yaml) |
| V4 Theorems 1.1–1.3 | [comparator.json](comparator.json) | [formalization.yaml](formalization.yaml) |

Both use the repository root as the Lake project. To check both sides of
the V5 comparison locally, run `lake build ChallengeV5 TuranUniversality.RegistryStructuralV5`.
On Linux, `lake comparator --config palomar/v5-structural/comparator.json`
compares the single selected declaration. The repository's **Palomar full
mechanical preflight** workflow offers the **V5 structural theorem** selection.
The official preflight uses the revision selected for the run.

## Preserved earlier README

The text below records earlier versions and checkpoints. Its statements that V5 was incomplete are historical; the completion record above and the new verification directory give the current status.

---

# Turing Universality in Hypergraph Turán Theory

**Lean formalization of Theorems 1.1, 1.2 and 1.3 as one Palomar project.**

Formalization author and responsible maintainer: **Xizhi Liu**.

Public repository: [xliu2022/turan-universality-lean](https://github.com/xliu2022/turan-universality-lean).

Mathematical source: Heng Li and Xizhi Liu, *Turing universality,
computability, and incompleteness in hypergraph Turán theory*, supplied V4
manuscript dated 8 November 2026. The source is included in
`source/turan_universality_V4.tex`; its authors retain their rights.

中文使用说明：[README.zh-CN.md](README.zh-CN.md).

## V5 continuation

Verification: the three V5 aggregate/target modules build successfully in 3,700 jobs. All 3,654 inventoried public declarations pass the standard-axiom audit; the source scan checks 741 Lean files, with no new holes or new-module warnings. All 700 protected old Lean files are byte-identical. The default entire-library build and V4 comparator were not rerun to completion; the precise checked scope is in the verification report.

**Causal-cylinder continuation (2026-12-10):** the actual vertical six-times bound and full eight-times energy comparison are now proved. On a fully declared covered finite model, its original edge polynomial is bounded by the raw macro polynomial minus the seven actual root-weighted physical defects plus the unchanged inner contribution. Under explicit macro, root-mass and inner cubic bounds, positive score now forces an embedded, equal-width initial-to-terminal cylinder with real ports and actual singleton state labels.

Finite commutation squares, horizontal boundary flags, arbitrary finite transition windows and all truncated binary-input prefixes are compiled into the same actual forbidden family. The cylinder reads every supplied table, including cyclic seams and overlapping windows. Its input-prefix theorem excludes short fake cycles by proving width greater than the input length plus two. The fixed universal-machine table and firing-squad correctness are still unproved.

The independent `Registry.structuralV5Statement` now records the exact strengthened target, including rank three, rational inner threshold, algebraic outer threshold, individual test coordinates `(c,0)/(0,c)`, and the precise compiler requirements. `V5SemanticTransfer` transfers all semantic conclusions from explicit three-uniform base data to every higher rank. It does not construct that base or prove the final target. See the [current detailed report](docs/v5-causal-cylinder-2026-12-10.md), [independent scope review](docs/v5-causal-cylinder-scope-2026-12-10.md), and [verification directory](docs/verification/v5-causal-cylinder-2026-12-10/).


This branch additionally proves all four conclusions of V5 structural suspension (Theorem 9.1), through `TuranUniversality.StructuralSuspension.structural_suspension`. See the [suspension proof and verification report](docs/v5-structural-suspension-2026-12-09.md).

The three-uniform development proves actual physical-module scores, the graph score with ambiguous vertices and missing-edge loss, root averaging, and fine localization with explicit constants. See the [physical-score report](docs/v5-physical-score-2026-12-09.md) and [fine-localization report](docs/v5-fine-localization-2026-12-09.md). It now also proves the unique positive macro maximizer, a genuine second-derivative bound on a relatively open convex region, explicit maximum-value estimates, and a squared-distance bound by eight times the macro score gap. See the [uniqueness and curvature report](docs/v5-macro-uniqueness-2026-12-09.md).

The actual macro optimizer's coordinates, its maximum value, and the normalized value are now proved algebraic over the rationals, at the same explicit thresholds. The proof connects an actual rational polynomial and a nonredundant affine chart to real stationarity and curvature, then applies a newly proved theorem on nondegenerate polynomial solutions. Exact rational score evaluation is also provided. See the [algebraicity report](docs/v5-macro-algebraicity-2026-12-09.md).

Executable rational approximation is now also proved. Given the finite macro data, an explicit coordinate enumeration, and a natural precision parameter `k`, a finite rational grid search followed by root averaging returns probability weights whose individual coordinates are within `2⁻ᵏ` of the actual optimizer under the established thresholds. It also returns rational intervals of width at most `2⁻ᵏ` containing the actual maximum `B` and its normalization `6B`; these value guarantees only need the root-averaging hypothesis. The denominator is computed from the actual polynomial coefficients. See the [effective approximation report](docs/v5-macro-effective-2026-12-09.md). This is a numerical approximation algorithm with certified error, not an encoded `Primrec` theorem or a minimal-polynomial/root-isolation algorithm; no efficiency bound is claimed.

Ambiguity deletion, a global mass-deficit bound, and actual equality structure are now proved. For compatible actual graphs satisfying explicit size conditions and an inner Lagrangian gap, deleting ambiguous mass `w` and dividing retained weights by `1-w` raises a high score by at least `-d_q log(1-w) ≥ d_q w`. Both endpoints retain the same actual graph and all its missing edges. The physical interfaces cover inner edges supported on either the declared or ambiguous side; the complete normalized declared inner weighting is preserved. For ambiguous-supported inner edges, the actual score plus actual defects plus `min(d_q,q⁻³)w` is at most `B`. Equality forces zero ambiguous weights, zero physical and missing-edge defects, and the proved unique macro optimizer on root/type aggregates. See the [ambiguity removal and physical equality report](docs/v5-ambiguity-removal-2026-12-09.md). These physical deletion interfaces use a global inner Lagrangian bound; the manuscript's weaker current-inner-coefficient deletion interface remains a separate obligation.

Finite protected random reduction is now proved at the level of actual finite graphs and their coarse decorations. Mass-proportional endpoint selection preserves the actual outer polynomial and retains the whole original normalized inner graph. Uncovered-pair merging terminates after at most the initial positive data support size minus one merge, fixes exterior/root coordinates, preserves every coordinate mean and the outer-score expectation, and does not decrease the expected decorated score. The two stages are composed into one finite law whose initial score is the polynomial of the actual union of the outer and inner edge sets. Linear and cubic terminal penalties, bad-event probabilities, and eventual category bounds now transfer to the initial weights. Active-first merging also has an exact cubic gain. See the [finite random reduction report](docs/v5-random-reduction-2026-12-09.md). This new reduction uses the current actual inner coefficient, without a global Lagrangian bound; it does not change the hypotheses of the earlier deletion theorems. The continuation below supplies finite endpoint-pattern legality and actual terminal expansion. Instantiation with the complete manuscript grammar and the limit-sampling passage remain separate obligations.

The strengthened V5 Theorem 1.3 remains incomplete. The current continuation below proves the actual finite cylinder forced by a positive score and compiles arbitrary finite causal window tables; the specified machine/synchronizer, concrete root codes, full three-uniform numerical and extremal classification, original-vertex edit stability, and encoded effectivity remain obligations. The generic canonical homomorphic-closure and density transfer for supplied finite grammar inputs is now connected below; identifying its actual model supremum with the manuscript's numerical formula remains part of the extremal analysis. The theorems take actual finite code data, compatibility, and explicit numerical thresholds; the earlier physical-graph results additionally take the actual inner graph's Lagrangian gap. Theorem 1.4 is excluded. The existing registry/comparator entry and results below remain the V4 statements.

**Previous verified continuation (2026-12-10, `dfe7f3b`):** all 22 previously uncompiled guarded/fiber/phase modules now pass the pinned Lean build. Six new modules and 42 new theorems connect the finite reduction to actual legal terminal graphs. The new `EndpointPatternLegality.MixedLegal` forbids present-edge patterns independently of vertex weights, matching the finite positive-pattern meaning. `EndpointProtectedReduction.exists_reduction_all_masses` retains the entire original inner graph, fixes root weights, preserves its normalized surviving payload, proves reducedness on the actual cloned outer graph after pooling, and selects a terminal actual score at least as large as the original. Empty and zero-mass inner graphs are included. The concrete rooted/typed causal grammar remains an input-instantiation obligation. See the [verified reduction report](docs/v5-guarded-reduction-verified-2026-12-10.md).

That checkpoint passed 3,560 build jobs and audited all 1,377 StructuralThree declarations and all 447 StructuralSuspension declarations. The earlier draft reports are historical checkpoints superseded by that verification. The V5 manuscript is included byte-for-byte as `source/turan_universality_V5.tex`.

**Previous verified continuation (2026-12-10, `c8b5af4`):** 17 further modules and 200 theorems compile any given finite positive decoded rule list into actual finite rooted three-graphs. Compatible core identifications, independent root choices, declaration certificates and private inner partners are composed with illegal-code and endpoint obstruction families. `RootedGuardedCompiler.unionFree_family_iff` identifies avoidance of the combined family with global code legality, rule legality, endpoint payload compatibility and endpoint shadow independence. `RootedGuardedCompiler.exists_normalized_reduction` preserves the same actual family through score-nondecreasing reduction and both completion operations, keeping the entire inner graph. The strict guarded semantics and a concrete heterogeneous matching catalogue are also compiled. See the [rooted compiler report](docs/v5-rooted-compiler-2026-12-10.md) and [independent scope review](docs/v5-rooted-compiler-scope-2026-12-10.md).

That checkpoint passed 3,590 build jobs and audited all 1,847 StructuralThree declarations and all 447 StructuralSuspension declarations. Its compiler excludes arbitrary candidate-membership atoms, and its rooted realization maps fix named roots and preserve the data sort.

**Previous verified continuation (2026-12-10, `547c0d1`):** 11 further modules and 143 theorems integrate arbitrary inner `P.HomFree` into the actual compiled family, derive the outer/inner split and endpoint set from a single actual graph, and complete ordinary root elimination for a supplied finite positive grammar. `RootedCompleteCompiler.model_iff` identifies avoidance of the full rooted family with the entire semantic model; its normalized reducer now obtains inner freeness and the endpoint conditions from that family. Exact partial-root presentations use the actual complement of assigned roots. Actual failed-pattern witnesses and the fresh-root repair proof feed the bounded root-search theorem. `RootedCompleteUnrooting.exists_model_iff` then identifies existence of a legal partial-root model with avoidance of a computable finite family of ordinary three-graphs. Output embeddings have no root-label or data-sort restriction. See the [complete rooted compilation and unrooting report](docs/v5-complete-rooted-2026-12-10.md) and [scope review](docs/v5-complete-rooted-scope-2026-12-10.md).

That checkpoint passed 3,604 build jobs and audited all 2,037 StructuralThree declarations and all 447 StructuralSuspension declarations. Its ordinary basis characterizes the class admitting a legal partial rooting by ordinary subgraph embeddings.

**Previous verified continuation (2026-12-10, `1d5f5d3`):** 12 further modules and 167 theorems connect that base class to its actual ordinary homomorphic closure, exact root-class partitions retaining individual data vertices, a computable finite canonical forbidden family, and ordinary Turán density. The output family is closed under simple homomorphic images. Every pair-covered free graph admits a legal partial rooting, every symmetrized free graph is canonical, and every free weighted graph has admissible compressed positive support. `RootedCompleteDensity.density_eq` proves that the ordinary density of the actual full output family equals six times the supremum of actual complete legal model scores. This identity includes degenerate edgeless-output cases and assumes no numerical extremal formula. See the [canonical family and density report](docs/v5-canonical-density-2026-12-10.md) and [scope review](docs/v5-canonical-density-scope-2026-12-10.md).

`RootedFreeReduction.exists_normalized_reduced` now takes any ordinary output-free weighted graph through actual support compression and a legal partial presentation to a genuine normalized reduced graph with no smaller score. Terminal bounds therefore control all ordinary free graphs and their ordinary density. Strict density excess is equivalent to a real finite normalized reduced witness. Exact partial-root weight transport also preserves every finite weighted homomorphism profile; the later normalized reduction asserts score monotonicity, not preservation of all profiles.

That checkpoint passed 3,617 build jobs. All 2,229 StructuralThree declarations and all 447 StructuralSuspension declarations pass the standard-axiom audit; all 179 previously verified three-uniform modules and 53 suspension modules remain byte-identical. No new proof holes, custom axioms or new-module warnings were introduced. The manuscript's specific machine code and rule inputs, the numerical identification of the model supremum, encoded primitive-recursive compilation, and final extremal and limit classification remain separate obligations. Strengthened Theorem 1.3 is still incomplete, and Theorem 1.4 remains excluded.

**Previous verified continuation (2026-12-10, `1cb677a`):** 27 further modules and 356 theorem declarations instantiate the concrete local physical grammar, extract actual state-correct H/V arrows and phase matchings, and prove that sufficiently small actual phase defect forces the four-position phase component. Zero phase defect concentrates all phase-domain mass in that component; both actual `Fin 4` templates and their root-weighted defect exchange symmetry are constructed. The strict complete compiler preserves the exact local rule semantics and connects this local grammar to a genuine ordinary forbidden family and its density. See the [physical grammar, phase and termination report](docs/v5-physical-grammar-phase-2026-12-10.md) and [independent scope review](docs/v5-physical-grammar-phase-scope-2026-12-10.md).

The actual effective network now satisfies the quantitative forward gate: below `a³/(8v)`, reachable weights exceed `a/2`, required incidences are present, and reachable directed cycles containing a time edge are impossible. `StructuralCausalTermination.phase_and_terminal_of_small_defect` connects actual rooted avoidance, the phase threshold and the effective threshold to a real seed-to-terminal-state path, with actual four-incidence time certificates at every step. `StructuralHorizontalEnergy.horizontal_defect_le` proves the complete horizontal defect bound directly from the compiled graph on the correct typed domains; the derived attachment bound is also complete.

The aggregate build passes 3,664 jobs. All 2,748 StructuralThree declarations and all 447 StructuralSuspension declarations pass the standard-axiom audit, with zero new-module warnings. All 191 prior three-uniform modules and 53 suspension modules remain byte-identical. The source-policy scan checks 704 Lean sources with only the original three Challenge placeholders. Some new theorem declarations reuse earlier path-energy infrastructure with narrow imports.

At that earlier checkpoint the effective threshold was an explicit premise: the global vertical component energy comparison was still open, although its local scalar bounds and conditional eight-times-defect assembly were proved. The complete machine transition, prefix and commutation rules, rigid code construction, full computation cylinder and halting identification, numerical supremum formula, final extremal/limit classification and original-vertex edit stability remain separate tasks. The strengthened V5 Theorem 1.3 is incomplete; Theorem 1.4 is excluded.

## Results

| Paper result | Formal theorem in `Solution.lean` | Mathematical content |
| --- | --- | --- |
| Theorem 1.1 | `TuranUniversality.Registry.main_theorem` | A primitive-recursive compiler from binary words to single forbidden 3-uniform hypergraphs. Ordinary Turán density is equal to a fixed rational threshold exactly on nonhalting inputs and strictly greater exactly on halting inputs. |
| Theorem 1.2 | `TuranUniversality.Registry.numerical_main_theorem` | A compiler jointly primitive recursive in the uniformity and input word, for every uniformity at least three; exact density scaling; input-independent finite templates with globally optimal uniform weights and free blowups. |
| Theorem 1.3 | `TuranUniversality.Registry.structural_main_theorem` | A jointly primitive-recursive structural compiler for every uniformity above one fixed threshold; one extremal profile and original-vertex edit stability in the nonhalting case; two nonempty compact separated phases, each homeomorphic to the entire inner extremal space, in the halting case. |

All three theorems are selected by **one** `comparator.json`, with
`definition_names: []`. Each theorem keeps its own existential quantifiers;
merging the entry does not add an assertion identifying their witnesses.
The proof development constructs compatible common data, as documented in
`verification/merge/statement-fidelity.md`.

The package contains all 419 project modules in the union of these three
proofs' source import closures, plus the merged statement, solution and
aggregate entry. Supporting results occur where required by those proofs.
Theorem 1.4, object-language ZFC internalization, the later independent
submissions and transcendental-density developments are outside this entry.
This is not a claim that the entire paper has been formalized.

## Statement and proof separation

`Challenge.lean` is an independent statement file with **12 Mathlib imports**,
538 lines and 21,767 bytes. It repeats the mathematical definitions needed
to read the three results. Its only three `sorry` terms are the deliberate
target-theorem placeholders required for statement comparison.

`Solution.lean` imports the three complete proof roots and does not import
`Challenge`. The proof development contains no unresolved `sorry` and does
not introduce custom axioms or use `native_decide`. The permitted axioms are
exactly `propext`, `Classical.choice` and `Quot.sound`. The current export and
axiom audits, rather than the lexical scan alone, are the evidence for this
trust boundary.

The Challenge is below Palomar's hard limits of 1,000 lines and 100 KiB. It
exceeds the 300-line readability recommendation; the combined mathematical
interface and all three full statements are deliberately kept visible.

## Build

Install [Elan](https://github.com/leanprover/elan), then run these commands
from this directory:

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
```

Pinned versions:

- Lean: `leanprover/lean4:v4.35.0-rc2`.
- Mathlib: `065356127b1dc0016f66b7283ce0ce2c4055aa55`.
- All transitive package revisions are recorded in `lake-manifest.json`.

The repository contains the complete project source, configuration, manuscript,
documentation, verification scripts and current verification evidence.
The original distribution archive also includes the exact checked Challenge and Solution exports as
`proof-exports/*.ndjson.gz`; see `docs/VERIFICATION.md` for replay commands.
These optional generated certificates are ignored by Git and are not needed
to compile or publish the source project.
Mathlib, the Lean toolchain and disposable build caches are fetched using
the pins above; they are not bundled. An initial build therefore needs
network access. The local preparation reused matching dependency and module
caches; the recorded Lake job total includes cache replays, not that many
freshly compiled project files.

## Verification

On 25 November 2026 Palomar mechanically verified Theorems 1.1–1.3 as
selected by `comparator.json` at commit `971e68d2122c3901a73a6187ce96ffc97d0f0729`.
Comparator matched all three statements and checked their axiom dependencies.
Lean, NanoDa and con-ron accepted the Solution export.
[Official verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/45563382429).

During the earlier local preparation, `bubblewrap` could not open a
`NETLINK_ROUTE` socket. The local build, axiom audits and direct Lean and
NanoDa replays succeeded. [Local results](verification/combined/RESULTS.json)
and [verification history](docs/VERIFICATION.md).

The normal sandboxed local check is:

```sh
bash scripts/verify-comparator.sh
```

It keeps Comparator's sandbox enabled and registers the toolchain's NanoDa
checker for the required-kernel phase. It is a local preflight, not a Palomar
submission. `docs/VERIFICATION.md` also records supported pre-export
comparison and direct kernel replay, with their precise limitations.

## Mathematical fidelity

Read `verification/merge/statement-fidelity.md` alongside the Challenge.
The main implementation choices are:

- Finite hypergraphs use labeled finite vertex types. Turán density is
  defined by an infimum, with convergence of the ordinary normalized
  extremal numbers proved.
- Halting uses a fixed binary partial-recursive evaluator, linked in both
  directions to a finite-state two-sided-tape interpreter. No literal
  step-for-step identity with the manuscript's one-sided presentation is
  asserted.
- The exact rational-threshold formula, density scaling, effectiveness and
  structural conclusions are retained. Some encodings and sufficient
  constants differ from the manuscript. The compiler functions have genuine
  `Primrec` proofs, although some fixed witnesses are selected using
  `Classical.choice`. The package does not supply an extracted executable
  compiler or a fully evaluated numerical threshold.
- Theorem 1.3 includes the specified finite-profile rounding and edit
  stability. In the halting case, each phase is homeomorphic to the entire
  inner extremal space, and the whole outer extremal space is homeomorphic
  to the product of `Bool` with that inner space. No additional claim is
  silently inferred from the prose following that theorem in the manuscript.

The source-closure manifest records the SHA-256 of each copied proof module.
The statement-merge report records copied declaration ranges and the
independent review of the merged interface.

## Preparing a Palomar submission

Use the public repository **`xliu2022/turan-universality-lean`** and the full
40-character SHA of the pushed commit to be reviewed. The Lean project is at
the repository root; the optional project and metadata path fields can be
left blank for this layout.
The selected comparator path is simply **`comparator.json`**; it selects all
three results. `formalization.yaml` supplies the title, abstract, source
provenance, human responsibility, AI-assistance disclosure and review status.

The provided workflows are:

- `.github/workflows/lean.yml`: source and metadata checks, compilation and
  the required-kernel local Comparator preflight.
- `.github/workflows/palomar-full.yml`: a manually dispatched call to the
  pinned official Palomar full mechanical preflight. The dispatcher supplies
  the truthful authorization relationship. It does not register an entry.

The official workflow and its `pipeline_commit` are both pinned to
`14aa8d6b3c2f14a8540605e37144560b9a00e7e7`. Run the full preflight from
[GitHub Actions](https://github.com/xliu2022/turan-universality-lean/actions/workflows/palomar-full.yml)
and use the exact commit of a passing run. Preflight does not register the result;
submission and registration are separate steps at
[Palomar's submission site](https://submit.palomar-registry.org/).
The release and verification records retain the publication status of the
original preparation run. The official rules remain authoritative:
[Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md).

## Provenance and license

The formalization is licensed under **Apache-2.0**; see `LICENSE` and `NOTICE`.
The finite-hypergraph and ordinary extremal-density foundations adapt two
files from Xizhi Liu's `improved-sidorenko-lean` at commit
`ba6f109bf01436ca15e55fdf5d35dbea85ffd9c9`, retaining their notices. Mathlib and
other dependencies retain their own licenses.

The pre-submission review was conducted by the agents listed in
[`formalization.yaml`](formalization.yaml), which also describes AI assistance during development.

### Earlier V5 source checkpoint (2026-12-09)

An earlier source-level continuation isolates positive inner-edge
certificates, cleans zero-weight inner edges without changing the actual
polynomial, constructs a corresponding finite protected random reduction,
and proves conditional positive mixed-pattern legality under literal outer-row
cloning. It also derives exact code-candidate and root-shadow properties
for the cleaned endpoints and connects the cloned graph polynomial to the
verified weight-pushforward formula. See
[positive private-partner report](docs/v5-private-partners-positive-cleaning-2026-12-09.md).
That report records an earlier source-only checkpoint. Those modules are
included in the successful current aggregate build and axiom audit reported
above. The strengthened V5 Theorem 1.3 remains incomplete; Theorem 1.4 is excluded.
