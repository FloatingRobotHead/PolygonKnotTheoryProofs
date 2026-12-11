# Analytic intrexagon: completion of the fixed-return formalization

## Result

Lean **4.36.0** accepts the complete fixed-return proof of the project's original main statement:

```lean
theorem Trefoil.FixedReturn.hasTrefoilHexagon_of_knotted
    (K : Trefoil.AnalyticKnot)
    (knotted : ¬Trefoil.IsUnknot (Set.range K.curve)) :
    Trefoil.HasTrefoilHexagon K

theorem Trefoil.FixedReturn.mainClaim : Trefoil.MainClaim
```

The endpoint is [Conclusion.lean](Trexagon/Intrexagon/FixedReturn/Conclusion.lean). Its only mathematical inputs are the original analytic knot and the assertion that its image is knotted. The fixed return, private windows, cutting planes, ordered replacement family, opposite knot statuses, local resolutions, and their ambient comparison are all constructed in the proof.

**Final verification: PASS.** The aggregate build, complete checked-declaration and dependency audit, positive and negative controls, dependency pins, and before/after project source hashes all passed. The complete final run took **245.6 seconds**. The machine-readable result records `whole_fixed_return_theorem_completed: true`.

This supersedes the earlier partial-completion reports retained in the package. Those reports describe previous stages of the work. The complete proof and the final verification evidence in this release are the current result.

## Exactly what the theorem says

The target remains the original `HasTrefoilHexagon` in [Trefoil/Statement.lean](Trexagon/Trefoil/Statement.lean). It supplies six parameters in increasing order in one period of the original curve, an injective polygon parametrization joining the corresponding six original curve points, and an ambient isotopy of that polygon to one of the two explicit torus-trefoil chiralities.

In particular, the formal conclusion includes all three substantive requirements: the vertices belong to the original analytic curve in cyclic order; the resulting polygon is embedded; and its knot type is a trefoil. The intermediate shortened curves are used to prove existence, while the concluding vertices remain points of the original curve.

`AnalyticKnot` is also unchanged. Its curve is periodic with period one, analytic on the real line, regular at every parameter, and injective on the half-open unit period. `IsUnknot` still means ambient isotopy to the project's explicit round circle. `AmbientIsotopic` still requires a family of homeomorphisms beginning at the identity, with both the forward and inverse families jointly continuous. These are the original project definitions, preserved byte for byte.

The checked corollary `mainClaim : MainClaim` matters because it uses the existing public proposition directly. The completed proof does not leave a separate geometric preparation condition to be established by its caller.

## What this continuation completed

The preceding release had the original-source graph families, ordered event selection, protected contraction, and radial-shell ingredients. The continuation closed both the local comparison and the global assembly. The principal additions are:

| Part of the proof | Completed construction | Main source |
|---|---|---|
| Actual crossing resolutions | Fix the transverse displacement direction before requesting the bump support and amplitude bounds | [SelectedResolutions.lean](Trexagon/Intrexagon/FixedReturn/SelectedResolutions.lean) |
| Resolution profile | Identify the actual bumped source trace with the bumped chord, unchanged suffix, and explicit radial-shell profile | [ResolutionProfile.lean](Trexagon/Intrexagon/FixedReturn/ResolutionProfile.lean) |
| Clearing and cone comparison | Transport the actual retained trace, perform the shell exchange, and undo the clearing motion | [LocalComparison.lean](Trexagon/Intrexagon/FixedReturn/LocalComparison.lean) |
| Earlier-chord protection | Derive uniform cone clearance from the original contact windows and unsupported-window order | [PreparationCones.lean](Trexagon/Intrexagon/FixedReturn/PreparationCones.lean) |
| Same-return status comparison | Choose a generic fixed return where the original and fully edited shortcuts have opposite statuses | [PreparationStatus.lean](Trexagon/Intrexagon/FixedReturn/PreparationStatus.lean) |
| Cutting planes | Prove density of suitable new left endpoints for the already fixed return | [PreparationPlanes.lean](Trexagon/Intrexagon/FixedReturn/PreparationPlanes.lean) |
| Private source geometry | Construct the height charts, disjoint rooms, and retained-point safety uniformly over later selected subfamilies | [PreparationGeometry.lean](Trexagon/Intrexagon/FixedReturn/PreparationGeometry.lean) |
| Actual prepared family | Convert the existing localized edits into exactly the ordered family with the required source budget and opposite statuses | [PreparedFamily.lean](Trexagon/Intrexagon/FixedReturn/PreparedFamily.lean) |
| Endpoint perturbation | Move each left endpoint rightward to a good cutting point through genuine relative ambient motions | [PreparedEndpointPerturbation.lean](Trexagon/Intrexagon/FixedReturn/PreparedEndpointPerturbation.lean) |
| Supported-cut restoration | Restore precisely the supported cuts while fixing the other private pieces and the same return | [SupportedPruning.lean](Trexagon/Intrexagon/FixedReturn/SupportedPruning.lean) |
| Global contradiction | Construct the remaining private stages and apply the checked crossing comparison to their opposite statuses | [PrunedComparison.lean](Trexagon/Intrexagon/FixedReturn/PrunedComparison.lean) |

### 1. Fixing the return without losing the status change

The existing project preparation gives arbitrarily small actual edits around a physical transition of the original shortcut. The edited crossing occurs strictly to one side of that original transition. The new interval lemma treats both possibilities: it finds an open interval where the original shortcut and the fully edited shortcut have opposite knot statuses and where the edited shortcut has no collision.

A generic return is then chosen inside that interval. This fixes one terminal point for the subsequent argument. Its supporting line has no third original curve point, and the required countability and tangent exclusions hold. The construction retains the opposite statuses of the two literal traces at that same terminal. It does not compare two traces with different return endpoints.

The spatial localization supplied by the earlier preparation is converted into the source-parameter budget needed for the cone argument. On a compact original arc shorter than one period, injectivity separates a source point from the compact image of parameters outside any prescribed source neighborhood. Finiteness makes this separation uniform over all original physical contact sites. [PreparationScale.lean](Trexagon/Intrexagon/FixedReturn/PreparationScale.lean) proves this conversion and applies it to both endpoints of every actual cut.

### 2. Preserving the actual edited trace while choosing anchored planes

For the fixed return, the new plane-supply theorem excludes a countable set of bad source points. It proves that suitable left endpoints are dense in every requested nonempty source interval. The same choice can avoid the critical points of a supplied private height.

The left endpoint is moved only slightly to the right; the right endpoint stays fixed. The source piece after this move is exactly the restored original prefix followed by the shortened chord. [EndpointPerturbation.lean](Trexagon/Intrexagon/FixedReturn/EndpointPerturbation.lean) constructs that graph family explicitly, proves its joint continuity, height identity, fixed endpoints, and exact trace, and extends the motion to a relative ambient isotopy.

The finite construction uses disjoint private rooms to protect every other old and new piece. It produces one actual ambient isotopy between the old fully edited trace and the newly chosen fully edited trace. The private heights, radii, rooms, and right endpoints are retained. Injectivity of the relative homeomorphism also preserves full closed-chord clearance from the return. Consequently both the knot-status comparison and the finished-chord condition survive the dense endpoint choices.

### 3. Removing supported cuts with an ambient motion

A supported window has a supporting halfspace whose boundary contains the fixed return. The anchored good plane at the left endpoint gives the strict inequality needed to keep the graph-to-chord interpolation away from the return. The existing relative graph machinery then constructs the local restoration while fixing a positive neighborhood of the return.

The new finite-composition lemma composes the time-dependent homeomorphisms themselves. It retains joint forward and inverse continuity, the identity at time zero, the fixed common exterior, and every individual final piece image. This is why the final restoration is an ambient isotopy of the full trace.

[OrderedSubfamily.lean](Trexagon/Intrexagon/FixedReturn/OrderedSubfamily.lean) proves the exact set identity after restoration. Keeping a subset of the chords and restoring the other original arcs gives precisely the completed trace of the source-ordered subfamily. The proof accounts for the closed endpoints of the source windows. Both possible orientations of the opposite knot statuses are preserved through this restoration.

### 4. Choosing geometric budgets before the later choices

Regularity gives a private height with positive derivative on a larger original source chart. Compactness separates that chart from the far original curve. Disjoint metric balls provide the private rooms around a finite set of original sites. These constructions precede the smaller cut endpoints and the nearby return.

The strongest preparation theorem chooses one source radius for every later injective subfamily of the fixed finite contact set. Thus the supported or unsupported partition may be chosen after the return is fixed without forcing a new geometric budget. The cone-protection radius is similarly chosen before the final endpoints. `PrunedComparison` combines the two budgets and the necessary terminal bounds, then constructs the actual private stage geometry for the retained subfamily.

This order of choices is part of the theorem statements and their proofs. The top-level assembly requests the small prepared cuts only after the uniform budget is available. Rightward narrowing preserves the budget because the new endpoint lies strictly between the original two endpoints.

### 5. Comparing the actual local resolutions

The local comparison identifies each actual source resolution with a trace consisting of the retained early original pieces, earlier inserted chords, the unchanged late original arc, the fixed return, and one bumped active chord. The radial-shell profile is obtained by an exact affine reparametrization of that chord.

The transverse displacement direction is fixed before the support and amplitude restrictions are requested. This allows the clearing geometry and cap confinement to be chosen before the actual pair of resolutions is produced. The entire displaced chord is proved fixed by the clearing motion: outside the bump support it lies on the protected chord, and inside the support the explicit bounds place it in the fixed cap.

The clearing motion transports the actual remote trace. Its required clearance follows from the constructed geometry and homeomorphism injectivity. The shell exchange is then applied to those actual transported traces, and the clearing motion is undone. The resulting ambient isotopy contradicts the opposite statuses of the selected resolutions unless the original curve already has the required trefoil hexagon.

The displacement vector is a constructed transverse direction normalized by the cutting-plane functional and horizontal for the private height. The proof does not need it to be a Euclidean perpendicular vector. This is an implementation of the needed transverse geometry with explicit algebraic conditions.

## Reuse of earlier project formalization

The proof uses established project results for the original physical transition, localized private cuts, graph replacement, ambient isotopy, radial motion, and trefoil recognition. The global preparation specifically reuses `Trefoil.Intrexagon.prepared_loss_at_all_scales`, which constructs stronger good-plane witnesses for the earlier cuts. Those witnesses are preparation data that are proved to exist.

After the return is fixed, the new argument constructs the anchored cutting planes it needs and applies the new anchored local comparison. The audit therefore distinguishes the global preparation ancestry from the local endpoints intended to avoid the older global `GoodCut` type. The global top-level endpoints are not advertised as avoiding every occurrence of that older type. The local weak-plane gates remain explicit and are retained from the previous release.

The forbidden-dependency checks separately exclude the named older final intrexagon theorems and the old cone and corner shortcuts targeted by this formalization. Their presence elsewhere in the project source archive does not make them proof dependencies. The audit follows the actual checked declaration types and values to establish the dependency claims.

## Verification

| Check | Result |
|---|---|
| Compiler | Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release) |
| Mathematical modules covered | 52 |
| Checked new/ported declarations, including private and generated | 815 |
| Public theorem constants, including generated constants | 594 |
| Constants in the complete proof-dependency closure | 58,552 |
| Project modules in actual proof dependencies | 213 |
| Project modules in the aggregate import closure | 371 |
| Explicit endpoint gates | 144 |
| Endpoints additionally excluding the old global GoodCut type | 134 |
| New axioms / unsafe declarations / partial declarations | 0 / 0 / 0 |
| Unapproved axioms in the complete proof closure | 0 |
| Forbidden older proof dependencies | 0 |
| Axioms actually used | `propext`, `Classical.choice`, `Quot.sound` |
| Pinned Git dependencies checked clean | 9 |
| Project source/configuration hashes stable during verification | 1080 |
| Positive control | PASS, including the unchanged MainClaim type |
| Intentionally invalid negative control | Rejected for the required type mismatch |
| Complete theorem flag | true |

The final run is recorded in [verification-result.json](evidence_round3_final/verification-result.json). The detailed checked declaration inventory, axiom result, endpoint checks, and required proof paths are recorded in [checked-declaration-audit.json](evidence_round3_final/checked-declaration-audit.json). The complete compiler output is retained in the same evidence directory.

The audit covers private and generated declarations as well as public ones. It traverses actual checked constant types and values with an explicit traversal budget, and it fails if traversal is incomplete. It checks the new modules and their transitive proof dependencies for unauthorized axioms, unsafe or partial declarations, and forbidden older endpoints. Required proof-path checks verify that the advertised constructions occur in the compiled proof.

The positive control imports the aggregate and uses the completed theorem at the original public type `MainClaim`, as well as applying the knot-specific theorem directly. The negative control deliberately tries to prove `False` using `True.intro`; it must fail for the intended type mismatch. [FixedReturnPositive.lean](Trexagon/verification/FixedReturnPositive.lean) and [FixedReturnNegative.lean](Trexagon/verification/FixedReturnNegative.lean) are included for inspection.

This was the normal Lake dependency-aware build with the matching external package cache. Lean and the community package revisions were checked, but the entire Mathlib library was not rebuilt from source during this verification. The archive excludes the compiler runtime and compiled cache; it includes the exact project sources, package manifest, proof audit, controls, and source hashes needed to reproduce the project build with those dependencies.

## Source preservation and size

All **1,021 original baseline Lean files remain byte-identical**. The protected statement and ambient-isotopy definitions, the toolchain file, and the Lake manifest also match both the original baseline and the previous expanded delivery. The comparison uses direct bytes and records SHA256 hashes.

| Mathematical source inventory | Modules | Lines | Explicit public theorems | Explicit private theorems |
|---|---:|---:|---:|---:|
| Previous delivery | 33 | 7,870 | 259 | 23 |
| New modules in this continuation | 19 | 3,803 | 125 | 12 |
| Additions inside three previous modules | 0 | 319 | 3 | 0 |
| **Current total** | **52** | **11,992** | **387** | **35** |

The three extended files are `OriginalResolution.lean`, `StageResolution.lean`, and `SelectedResolutions.lean`. Their changes add the uniform-resolution wrappers needed to fix the direction before requesting support and amplitude bounds. Every previous line in those three files is retained in its original order; no old line is removed or replaced. The other thirty previously delivered mathematical modules are byte-identical.

These are source inventory counts, including comments and blank lines in the line totals. Generated Lean declarations are excluded from the source-theorem counts, so those totals should not be confused with the checked-declaration counts in the compiler audit. They measure the delivered implementation, not a percentage of mathematical difficulty. The independent comparison is in [final-source-comparison.json](evidence_round3/final-source-comparison.json), with a readable account in [source-inventory-review.md](evidence_round3/source-inventory-review.md).

## Independent semantic review

The source reviews checked the exact public target, the order of the choices, preservation of the same return throughout, the direction of the ambient-isotopy status transfers, the source budget after narrowing, and the restored-subfamily identity. They found no remaining supplied geometric or knot-status premise in the final theorem. They also distinguish mathematical source review from the compiler's checked-dependency audit.

The detailed reviews are [audit-semantic-review.md](evidence_round3/audit-semantic-review.md) and [manuscript-final-review.md](evidence_round3/manuscript-final-review.md). They disclose the legacy local-preparation ancestry and the transverse-frame implementation choices rather than treating the formal proof as an independent redevelopment of the entire project.

## Reproducing and using the proof

The required compiler is Lean **4.36.0**. Mathlib remains pinned to:

```text
fc4f59e577feb1a4956671bc04ac18aaaf8cd842
```

With the pinned Lean toolchain available, enter the included `Trexagon` directory and use:

```bash
lake exe cache get
lake build +Intrexagon.FixedReturn:olean
```

From the package root, run the complete verification procedure with Python 3.11 or newer:

```bash
python verify_fixed_return.py --output verification_local
```

An installation whose binaries are not on `PATH` can be supplied through `--lean-bin /absolute/path/to/lean/bin`. The verifier checks the pin and rejects mismatches; it does not change the toolchain or dependency revision to make the build succeed.

For downstream Lean use:

```lean
import Intrexagon.FixedReturn

open Trefoil Set

example (K : AnalyticKnot) (hK : ¬IsUnknot (range K.curve)) :
    HasTrefoilHexagon K :=
  FixedReturn.hasTrefoilHexagon_of_knotted K hK

example : MainClaim := FixedReturn.mainClaim
```

The mathematical formalization of the fixed-return proof of `MainClaim` is complete. Additional work can improve exposition, streamline imports, or consolidate reusable helpers; the theorem does not depend on completing any of those tasks.
