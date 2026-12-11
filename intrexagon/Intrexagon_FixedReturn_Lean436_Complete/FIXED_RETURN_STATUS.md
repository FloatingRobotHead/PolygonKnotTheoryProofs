# Analytic Intrexagon: fixed-return formalization in Lean 4.36

## Result

This pass implements **11 new mathematical modules** and ports **2 existing recognition modules** to Lean **4.36.0**. Together they contain **2,789 lines** and **85 explicitly declared public theorems**: 82 in the new modules and 3 in the ported modules. Generated structure lemmas and compiler-generated declarations are counted separately in the audit.

The main completed mathematical results are the uniform original-arc cone-extraction lemma under the manuscript's weaker anchored plane condition, the radial ambient-isotopy construction of Appendix B, supported-cut restoration relative to the fixed return, and the local geometry of an advancing chord crossing that return. The retained-original-arc/fixed-earlier-chord distinction is explicit in the cone-clearance results.

**The complete proof following the new fixed-return argument is not yet assembled.** In particular, the code does not claim the full edited-loop cone-comparison lemma, the global choice and preparation of all fixed-return windows, or the identification of nearby family states with the two physical crossing resolutions.

The aggregate import is `Trexagon/Intrexagon/FixedReturn.lean`. The original public definitions of `AnalyticKnot`, `HasTrefoilHexagon`, `AmbientIsotopic`, and `AmbientIsotopicFixing` are unchanged. All 1,021 Lean source files in the supplied baseline are byte-for-byte unchanged; the Lake configuration only gains the new module registrations.

## Implemented modules

All names below are in the namespace `Trefoil.FixedReturn`, except the two pre-existing recognition modules.

| Module | Lines | Main mathematical content |
|---|---:|---|
| `AnchoredGeometry.lean` | 336 | Weak anchored cutting planes; source reversal and reanchoring; simple original closures; their disjointness; independent crossing frames. |
| `AnchoredConeGeometry.lean` | 152 | A single positive scale bound for all original cone collisions, with strict source and fraction bounds and the `CurvedSix` certificate. |
| `AnchoredRecognition.lean` | 354 | Full `HasTrefoilHexagon` from that certificate; uniform cone clearance in both source orientations. |
| `Recognition.lean` | 98 | Three transverse positive cyclic piercings imply an embedded hexagon ambient isotopic to the explicit torus trefoil or its mirror. |
| `RadialMotion.lean` | 317 | Actual ambient isotopies of radial graphs, including closed shells and punctured balls, fixing the return ray and required boundaries. |
| `AdvancingChord.lean` | 190 | The actual advancing-chord family; joint continuity including the zero cut; fixed endpoints; height preservation; injectivity; exact trace. |
| `ChordCollisions.lean` | 257 | Finiteness and isolation of fixed-return collisions; moving-endpoint transversality; projected crossings; signed-height derivative and sign change. |
| `ProjectedCrossing.lean` | 170 | Explicit analytic crossing-fraction functions, their uniqueness, and their relation to signed height. |
| `Restoration.lean` | 291 | Halfspace and unavailable-hull restoration using the weak plane, with an actual ambient isotopy fixing a positive neighborhood of the complete return. |
| `Support.lean` | 169 | Stronger supported-window result: only the fixed active endpoint C must lie in AFC; the advancing endpoint D is unrestricted by that plane. |
| `ConeClearance.lean` | 236 | Point-dependent cutoff contraction on retained original pieces, fixed earlier chords, explicit corner-protection adapters, and a radial separator for compact disjoint pieces. |
| `ThreePiercingChamber.lean` | 160 | Ported existing positive-incidence-to-chamber algebra. |
| `ThreePiercingTransverse.lean` | 59 | Ported existing transversality-to-independent-frame argument. |

Line counts include comments and definitions. They measure the delivered source, not a percentage of the manuscript proved.

## 1. Uniform cone extraction with the correct plane hypothesis

`AnchoredGoodCut K a f` records a plane through the two return endpoints A and F, transversality at every original curve point in that plane, and noncollinearity only for triples containing A or F. It does not assume the older global `GoodCut` condition, which excluded every collinear triple in the plane.

`OriginalArcCut K a c d f G` requires the cyclic source order

\[
a<c<d<f<a+1,
\]

the two other plane hits C and D, and a proper interior crossing of CD with AF. The code derives the simple closures of the original arcs by AC and DF, their disjointness, and the necessary independent frames. Those properties are proved, rather than inserted into the new cut structure as additional supply fields.

The principal endpoint is:

```text
Trefoil.FixedReturn.original_arc_cone_collision_supplies_hexagon
```

For the original arcs S = K([a,c]) and T = K([d,f]), it proves the quantifier order

\[
\exists\delta\in(0,1]\;\forall\varepsilon\in(0,\delta),
\quad
C_A(S)\cap\bigl((1-\varepsilon)T+\varepsilon(D+F)/2\bigr)\ne\varnothing
\Longrightarrow \operatorname{HasTrefoilHexagon}(K).
\]

The scale is uniform over the entire collision parameter box. The conclusion is the existing full public predicate: six original source parameters in cyclic order, an injective polygon map, and an ambient isotopy to the specified torus trefoil or its mirror.

This completes the local conclusion of manuscript Lemma 8. The internal recognition proof reuses and adapts the project's local source-perturbation and chamber arguments. In one local step it moves an original terminal source point instead of following the manuscript's particular perturbation of D. The resulting theorem has the required hypotheses and conclusion, and every final vertex is still an original point of K. It does not invoke an older final Intrexagon theorem.

The two clearance corollaries are:

```text
original_arcs_clear_at_all_small_scales
early_arc_clears_late_cone_at_all_small_scales
```

The second is oriented for the cone-comparison argument: contracting the early original arc toward (A+C)/2 clears the cone from F over the late original arc at every sufficiently small positive scale.

## 2. Recognition from three transverse piercings

The new `Pierces` predicate consists of strictly positive segment and triangle barycentric coefficients, together with linear independence expressing a nondegenerate triangle and transverse segment direction. It contains no knot-theoretic conclusion.

`three_piercings_trefoil` proves that the three cyclic piercings

\[
AB\pitchfork\triangle CDE,\qquad
CD\pitchfork\triangle EFA,\qquad
EF\pitchfork\triangle ABC
\]

give an embedded polygon ambient isotopic to a torus trefoil or its mirror. `hasTrefoilHexagon_of_three_piercings` converts original-curve vertices in cyclic source order into the project's public inscribed-trefoil predicate.

The two algebraic recognition files were already present elsewhere in the project. They were copied into this pinned project and freshly compiled with Lean 4.36. Their previous compilation history was not used as evidence for the new run.

## 3. Radial motion is an ambient isotopy

`RadialMotion.lean` constructs a time-indexed family of homeomorphisms and proves joint continuity both of the maps and of their inverses. The initial map is the identity. The motion preserves radius, fixes the center and the return ray, and takes the first radial graph to the second.

The supported version fixes every radius where the profiles agree. The closed-shell theorem fixes both shell boundaries and the exterior. The punctured-ball theorem permits profiles with no limiting direction at the center: continuity there follows from preservation of the norm.

The endpoint `radial_traces_ambient_isotopic_fixing` establishes the actual project relation `AmbientIsotopicFixing`, including the whole return ray in the fixed set. Thus this component establishes the abstract radial-graph motion asserted in Appendix B. Producing the appropriate protected shell and radial profiles from the complete singular edited curve remains a separate geometric step.

## 4. The advancing chord and its crossing coordinates

The advancing family is defined, not assumed. For a height graph g on [c,e], it is the chord from g(c) to g(d) before the active endpoint d, followed by the retained original graph after d. A divided-difference formula removes the apparent singularity at d=c.

The code proves:

- The zero cut is exactly the original graph.
- Both window endpoints remain fixed.
- The family is jointly continuous in d and the source/height variable.
- Its height coordinate is unchanged, so each window trace is injective.
- Its image is exactly the inserted chord united with the retained original suffix.

The continuity assumptions are `ContinuousOn g (Icc c e)` and `DifferentiableAt ℝ g c`. The height-coordinate identity is an explicit hypothesis. The integration that obtains this parameterization from each chosen original source window is not yet part of the global construction.

For a proper collision of CD with fixed AF, `ChordCollisions.lean` proves that D belongs to the fixed plane AFC. Analyticity and transversality give finitely many such parameters on every compact interval, without a separate global nonplanarity assumption for this finiteness result. Each event can be isolated in a window, and the moving endpoint velocity is transverse to both chord directions.

`ProjectedCrossing.lean` then constructs analytic functions lambda, mu and z in the frame

\[
\bigl(K'(d_0),K(d_0)-K(c),K(f)-K(a)\bigr).
\]

They satisfy, near d0,

\[
\operatorname{edge}(C,K(d),\lambda(d))-
\operatorname{edge}(A,F,\mu(d))=z(d)K'(d_0),
\]

with both fractions strictly inside (0,1), and are unique among all real fractions. This supplies the differentiable positive fraction required by the signed-height lemmas. For the normal height beta,

\[
\beta(d)=\lambda(d)\bigl(N(K(d))-h\bigr),\qquad
\beta'(d_0)=\lambda(d_0)N(K'(d_0))\ne0.
\]

The sign-change conclusion on the two sides is also proved. The remaining physical-resolution comparison requires a controlled bump and an ambient motion of the surrounding curve; it does not follow merely from the scalar sign calculation.

## 5. Supported replacements preserve the returned trace

The strongest supported-window endpoint is:

```text
Trefoil.FixedReturn.restore_supported_active_cut_relative
```

Only C needs to lie in the anchored good plane AFC. The original advancing point D can be any later point inside the supported window. A nonzero supporting height through AF must be strictly positive at C: otherwise the local minimum at C and the independent frame supplied by the good plane force the supporting functional to vanish.

The entire graph interpolation therefore avoids AF. The existing proved graph-motion engine then gives a genuine ambient isotopy fixing a positive neighborhood of the complete return. The relative endpoint includes AF explicitly in the source and target returned traces and fixes the retained trace throughout.

The remaining hypotheses are concrete: a contact-free return, a strictly increasing graph coordinate on the cut interval, the local ball bound, and a location condition putting retained pieces in the fixed region of the motion. Those location conditions must still be supplied simultaneously by the global window preparation. The result does not assume the desired isotopy as an input.

The unavailable-hull version in `Restoration.lean` constructs its supporting halfspace from projected-hull geometry and then proves the same kind of actual relative restoration.

## 6. Retained pieces, fixed chords, and what the separator covers

`ConeClearance.lean` keeps the retained original subset R separate from the earlier chord set J. It chooses one positive scale threshold before R, J, and the point-dependent scale function eta. It proves clearance of the contracted R united with fixed J from the late cone.

The scale may vanish or approach zero. Points where it vanishes must already miss the cone, and J must miss the cone. The customary displacement

\[
Y\mapsto Y+\varepsilon\chi(Y)(M-Y)
\]

is a proved specialization. No positive lower bound on the cutoff is assumed.

For compact pieces and a continuous cutoff, the code constructs a radial separating homeomorphism taking the original late arc inside the unit ball and the contracted retained/fixed early pieces outside the closed unit ball. This is an actual separator for strictly disjoint pieces.

The complete corner connections sharing the crossing point X are not included in that unconditional separator result. The corner adapter explicitly requires original corner clearance and a realizing homeomorphism fixing the corner. These remain obligations for the full cone-comparison proof.

## Verification and scope

The environment is pinned to:

```text
Lean:    4.36.0
Mathlib: fc4f59e577feb1a4956671bc04ac18aaaf8cd842
```

The stock compiler distribution was downloaded and its SHA256 checked against the official release metadata. All nine dependency source checkouts match their exact manifest revisions and have clean Git status. Mathlib's matching compiled community cache was reused; Mathlib was not independently rebuilt in full from source.

The final verification run completed with **PASS**. Its aggregate build succeeded, its checked-declaration audit succeeded, its positive proof control succeeded, and its deliberately invalid proof was rejected for the expected type mismatch.

| Final verification quantity | Result |
|---|---:|
| Mathematical modules audited | 13 |
| Source-declared public theorems | 85 |
| Checked declarations, including generated/private declarations | 183 |
| Actual type/proof dependency constants | 50,821 |
| Project modules in the actual proof dependency closure | 83 |
| Project modules in the aggregate import closure | 183 |
| Explicit endpoint dependency checks | 19 |
| Endpoint checks additionally excluding old global `GoodCut` | 16 |

The mathematical modules were freshly compiled during this pass. The final verifier runs a dependency-aware aggregate build, inspects checked declarations, traverses actual type and proof dependencies, checks the preserved public-source hashes, and runs positive and deliberately invalid proof controls.

The compiled audit includes private and generated declarations. It rejects new axioms, unsafe or partial definitions, nonstandard axiom dependencies, and use of the listed older final endpoints or older cone-extraction conclusions. Selected weak-plane endpoints are also checked for absence of a dependency on the old global `GoodCut` definition. The accepted foundation set is exactly:

```text
propext, Classical.choice, Quot.sound
```

`evidence_final/verification-result.json` records the final build and audit status, exact commands, dependency identities, source and output hashes, and the imported project-module closure. `evidence_fixed_return/audit-release.json` records the checked-declaration inventory, dependency exclusions, and source-stability checks. The logs retain unsuccessful development attempts as well as final successful runs.

The mathematical interfaces and their relationship to the manuscript received an assistant review, including a separate audit agent's review. Kernel checking certifies the formal deductions. It does not by itself certify that an unassembled collection of local theorems proves the whole manuscript.

## Remaining work for the complete fixed-return proof

1. **Choose and prepare all windows after fixing F.** Supply the manuscript's anchor/partner/plane-selection hypotheses and the original and edited shortcuts of opposite status while preserving the same return AF.
2. **Assemble the whole advancing family.** Convert original local arcs to the proved height-graph model, glue the window motions to the retained knot, establish the required uniform clearance, and insert the unsupported cuts in the required order.
3. **Compare actual family states to physical resolutions.** Use the constructed analytic crossing fractions and signed separation to build the protected normal bump and prove the ambient identification on both sides. Then instantiate the finite status-change selection.
4. **Complete the edited-loop cone comparison.** Derive original corner clearance, construct the cutoff ambient isotopy with its fixed sets, and build a separator for the complete loops sharing X with the prescribed planar cap. The proved radial isotopies can then be applied to the resulting shell.
5. **Close the final contradiction.** Connect the selected crossing, earlier-chord cone protection, and the full cone comparison to the actual public inscribed-trefoil conclusion.

These are substantial remaining geometric and integration steps. The package contains no new unconditional theorem claiming that they have been completed.

## Reproduction

With Lean 4.36 available, use the exact supplied `lean-toolchain` and `lake-manifest.json`. Do not update the dependency revision.

```sh
cd Trexagon
lake exe cache get
lake build +Intrexagon.FixedReturn:olean
cd ..
python3 verify_fixed_return.py
```

For a stock installation outside PATH:

```sh
python3 verify_fixed_return.py --lean-bin /absolute/path/to/lean-4.36.0-linux/bin
```

The verifier requires Python 3.11 or later and writes a new `verification_run` directory by default. It deliberately compiles `FixedReturnNegative.lean`, whose invalid proof must fail for the intended type mismatch. That file is a control and is excluded from the package's ordinary build targets.

The compact source archive includes the extant project sources needed for reuse, the new modules, the exact pins, the verifier, and the evidence. It excludes the multi-gigabyte compiler installation and compiled dependency cache.
