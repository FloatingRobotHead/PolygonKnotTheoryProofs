# Final manuscript comparison and composition review

## Verdict and verification boundary

**Source review: pass. No mathematical gap was identified in the reviewed final composition.** The public endpoint in [Conclusion.lean](../Trexagon/Intrexagon/FixedReturn/Conclusion.lean), `Trefoil.FixedReturn.hasTrefoilHexagon_of_knotted`, assumes only an `AnalyticKnot K` and `¬IsUnknot (range K.curve)`. The second endpoint, `Trefoil.FixedReturn.mainClaim`, has the project's original `Trefoil.MainClaim` type. The preparation, same-return change of status, actual private stage geometry, anchored planes, supported pruning, local resolutions, and comparison are produced inside the proof.

**Observed compiler status:** [conclusion_build_1.log](conclusion_build_1.log) ends with successful construction of `Intrexagon.FixedReturn.Conclusion` and `Build completed successfully (8224 jobs)`. [pruned-comparison-lake-01.log](pruned-comparison-lake-01.log) records a successful build and exit code zero. These are observed component-build results. The final frozen aggregate declaration, dependency, and axiom audit was still a separate pending check when this report was written. Its results and declaration counts must be taken from its own evidence, not from this report.

This review compared the final assembly with the attached *Analytic_Intrexagon_Return_With_Outline.pdf*, especially Theorem 1 and Lemmas 3–8. It directly inspected `Conclusion`, `PreparedFamily`, `PreparationStatus`, `PreparationScale`, `PrunedComparison`, `SupportedPruning`, the ordered subfamily identities, and the stage-to-physical comparison. The reviewer also implemented several of the lower-level geometry and resolution modules, including `PreparationGeometry`, `PreparedEndpointPerturbation`, and `StageComparison`. Review of those modules is therefore an interface and composition cross-check, not an independent authorship review. No mathematical source was changed during this review. A separate reviewer has recorded complementary findings in [audit-semantic-review.md](audit-semantic-review.md).

## 1. The endpoint has the original mathematical meaning

The unchanged definitions in [Trefoil/Statement.lean](../Trexagon/Trefoil/Statement.lean) give the following concrete content to the result.

- `AnalyticKnot` is a period-one analytic curve in three-dimensional Euclidean space, with nonzero derivative at every parameter and injectivity on one half-open period.
- `HasTrefoilHexagon K` provides six strictly increasing source parameters in `[0,1)`. Its vertices are the values of the original `K.curve` at those parameters.
- The polygon map uses each consecutive closed-segment formula with a half-open edge parameter. Its required injectivity is the embedded-polygon condition, including the final edge back to the first vertex without double-counting vertices.
- The polygon image is ambient isotopic to `torusTrefoil m` for a Boolean `m`. This is the displayed `(2,3)` torus trefoil or its reflection, not an unspecified knot or a trefoil recognition predicate left unconnected to the displayed model.
- `AmbientIsotopic` requires homeomorphisms starting at the identity, with maps and inverse maps jointly continuous in time and space. The relative variants additionally fix their protected sets throughout the motion.

These definitions match Theorem 1. In particular, the conclusion does not require polygon edges to avoid the rest of the original curve. That extra condition is absent from both the manuscript and the target. The recognition route returns vertices on the original analytic source; edited-curve vertices are not substituted into the final target.

## 2. Choice order is sufficient for the final application

The principal choices occur in the following order. Later objects are not used to choose a purportedly earlier uniform radius.

| Choice | What has already been fixed | What remains uniform afterward |
|---|---|---|
| Exposed anchor `a`, original transition `t`, finite physical contact set | Original analytic knot and its nontrivial status | The requested source budget may still be arbitrarily small |
| Original contact windows and one positive comparison budget `η` | `a`, `t`, the whole original finite contact set | Nearby terminal `f`, cut endpoints, private rooms, and supported subset |
| Actual prepared fixed return `f`, ordered cuts, graph data | The requested `η` | The left endpoints may still be narrowed inside the prepared cuts |
| Anchored planes at new left endpoints | The same `a,f`, old private rooms, old right endpoints | Which windows will be restored as supported |
| Unsupported ordered subfamily | The same `a,f`, original contact windows and narrowed cuts | Private stage geometry is constructed for this actual subfamily |
| Selected ordinary crossing and transverse direction `N` | The ordered fixed-return process and opposite endpoint statuses | Cap size, bump support interval, and amplitude bound |
| Separator and admissible profile bounds | The actual selected crossing and that fixed `N` | Arbitrarily small opposite-sign actual resolutions |

The finite-site quantifier order in `private_stage_geometries_near_finite_sites` is significant. Its radius is chosen using the entire finite original contact set before `f`, the number of selected cuts, or the supported/unsupported partition is known. `PrunedComparison` then applies this construction to the chosen subfamily. It does not choose a radius from the eventual subfamily and retrospectively claim uniformity.

The common-frame issue reported in the previous round is repaired in the endpoint actually used here. `exists_selected_uniform_opposite_resolutions` chooses `N` before the subsequent support and amplitude choices. In `StageComparison`, the separator is first constructed for this `N`; only then is the uniform resolution theorem asked for a profile supported inside the resulting interval and amplitudes below the resulting bound.

## 3. The same fixed return retains opposite statuses

[PreparationStatus.lean](../Trexagon/Intrexagon/FixedReturn/PreparationStatus.lean) does not independently select two different terminal parameters and then compare their traces. `LocalizedLoss.opposite_interval` constructs an actual open interval on which the original shortcut and the prepared edited family have opposite unknot statuses at each common terminal parameter.

The two possible orders of the original transition and the edited transition are both covered. If the edited transition lies before the original one, the interval is on the later side of the edited transition and the earlier side of the original transition. If the order is reversed, the other side interval is used. The local regularity condition supplies strict separation of the two transition times. `generic_fixed_return_opposite` chooses a generic return center inside this open interval. Consequently the two traces compared afterward have exactly the same terminal `f` and exactly the same return segment `AF`.

[PreparationScale.lean](../Trexagon/Intrexagon/FixedReturn/PreparationScale.lean) converts small spatial support into small original source parameters by compactness and injectivity on an interval shorter than one period. The spatial scale is chosen after the requested source budget. Thus the source proximity needed by the later uniform contact-window theorems is actually proved for all endpoints; it is not inferred merely from their spatial proximity.

[PreparedFamily.lean](../Trexagon/Intrexagon/FixedReturn/PreparedFamily.lean) sorts the actual cuts into `OrderedWindows`, restricts their existing `GraphCutData` to the actual terminal `f`, and proves exact trace identities. The initial prefix trace is the original shortcut at `f`; the final prefix trace is the actual edited family at that same `f`. Avoidance of the edited event set gives full closed-chord/closed-return disjointness for every finished cut.

The later proof never replaces this fixed return. Sorting, endpoint narrowing, supported restoration, ordered insertion, the ordinary crossing, and both local resolutions all retain this same `a,f`. Auxiliary returns or secants used inside contact-order arguments supply geometric consequences only; they are not substituted for the actual stage return.

## 4. Endpoint adjustment is an actual ambient motion

The new cutting planes are selected by moving each left endpoint rightward inside its existing private graph cut. [PreparedEndpointPerturbation.lean](../Trexagon/Intrexagon/FixedReturn/PreparedEndpointPerturbation.lean) supplies more than continuity of the resulting vertex positions.

For each cut it constructs an ambient isotopy from the old chord to the union of the restored original prefix and the new chord. The original height coordinate, private room, and right endpoint are retained. `graphCutData_narrow_left` updates the retained-safety statement to include the newly restored original prefix. Other rooms and the fixed return are protected throughout the motion. The full original-chord/return disjointness is transported through the actual homeomorphism and restricted to the new chord.

The finite composition is then identified with the exact final trace of the narrowed ordered windows. `Conclusion` transfers final unknot status through this ambient isotopy in the correct direction in both branches of the opposite-status disjunction. The initial trace is unchanged by the exact `prefixTrace_zero` identity.

The new left endpoint need not continue to lie before the metadata contact site. This is not an omitted hypothesis: the subsequent arguments require membership in the original contact neighborhood, source ordering of windows, and private graph control. Both old endpoints were within `η` of the site, so every new endpoint between them remains within that same budget. `Conclusion.newClose` proves this explicitly.

## 5. Supported pruning restores exactly the required originals

In [PrunedComparison.lean](../Trexagon/Intrexagon/FixedReturn/PrunedComparison.lean), support is tested on the original fixed contact window around each physical site. It is not redefined using the narrower chord after generic plane selection. The retained index set consists exactly of the unsupported windows.

[Support.lean](../Trexagon/Intrexagon/FixedReturn/Support.lean) and [SupportedPruning.lean](../Trexagon/Intrexagon/FixedReturn/SupportedPruning.lean) give actual relative ambient restoration. The supporting-height strictness at the chosen left endpoint follows from the anchored plane hypothesis and transversality. Only the left endpoint is required to lie in that chosen plane during this restoration argument; the code does not silently assume that the finished right endpoint does too.

Each restoration fixes the original curve outside its cut, the fixed return, and both possible versions of every other cut. The latter protection follows from the disjoint private rooms and the proved containment of the original arc and chord inside the appropriate room. `finite_private_isotopy` composes genuine ambient isotopies, including the required inverse continuity, instead of merely composing endpoint maps.

The exact `mixedTrace` and ordered-subfamily identities show that the omitted cuts have been replaced by their whole original arcs, with boundary points included. The selected cuts remain in original source order. The final trace of the selected process is ambient isotopic to the old full edited trace, and its initial trace is the same original shortcut. Hence opposite statuses survive pruning. The empty selected family is included in the definitions and identities; there is no unjustified nonemptiness assumption.

## 6. Local geometry and the cone comparison are connected to the actual stages

The final comparison is not left conditional on an unexplained `PrivateStageGeometry` record. `PrunedComparison` invokes the actual finite-site construction after selecting the unsupported subfamily. This supplies a larger strict height chart, nonzero height derivative, original-arc containment, and retained safety, including safety of already inserted chords. Separation of original remote pieces uses compactness and original injectivity; separation of earlier chords uses their private rooms.

`contact_windows_private_opposite` derives earlier-chord cone protection from the original contact windows, unsupportedness, and source order. It does not assume the desired cone clearance at the final unconditional endpoint. The retained original set `R` and the previously inserted chord set `J` remain separate in the exact stage decomposition. This is necessary because cone recognition uses original points in `R`, whereas `J` is controlled by the order argument.

The weak-plane corner arguments handle closed triangle boundaries using actual active-chord attachment exclusions. They do not replace this geometric information with an unanchored no-collinear-triples condition involving arbitrary `C,D` and a third original point. Thus the use of `AnchoredGoodCut` in the local comparison is substantive.

The clearing and separator chain constructs actual maps. Point-dependent cutoff contraction is accompanied by its support, Lipschitz control, fixed protection, and joint inverse continuity. Zero-cutoff points and the protected crossing ball are treated explicitly. The radial separator has a proved flat cap for the chosen transverse direction, and the closed-shell exchange is transported back through the actual ambient clearing and radial chart. Set clearance is not used as a substitute for an ambient isotopy.

`PrivateStageGeometry.resolutionTrace_early_late` proves the exact equality between the actual source-based resolution and the full physical trace used by `physical_resolutions_equivalent`. Prefix support makes the original suffix unchanged. The final contradiction composes the resulting full-trace isotopy with the two opposite unknot statuses. It does not need to classify the nontrivial side as any particular knot type.

## 7. Faithful proof variations and reuse disclosures

Two differences from the manuscript's presentation should remain explicit in any account of this formalization.

First, the same-return opposite-status preparation reuses the existing proved construction of localized edited moving-return losses and extracts a suitable side interval. It does not reproduce the manuscript's preliminary detour argument line for line. The output is nevertheless the precise same-`F`, original-versus-fully-edited opposite-status pair required by the fixed-return proof.

Second, the local bump direction is a constructed transverse vector that preserves the private height, not necessarily a Euclidean normal to the cutting plane. It satisfies the proved cutting-normal and private-height equations, and the separator is built with a height annihilating that same vector. Both actual neighboring source stages are related by proved ambient motions to these concrete bumps, and their full physical traces are compared. Therefore the final theorem does not depend on an unproved identification with a separately stipulated perpendicular-bump model. The formal bumps should nevertheless not be described as literally perpendicular when reporting the implementation.

There is also an important dependency distinction. `PreparationStatus` calls the legacy proved `Intrexagon.prepared_loss_at_all_scales`. That preparation constructs `AvoidingGoodCut` and full `GoodCut` witnesses. Accordingly, **the complete unconditional theorem is not claimed to have a dependency closure free of the old full-good-plane notion**. The new fixed-return anchored-plane supply, local geometry, supported pruning, and pruned conditional comparison have separately audited weak-plane requirements. Reusing stronger witnesses inside the older preparation is mathematically permitted and creates no extra public hypothesis, but its ancestry must be disclosed.

Source review shows the intended constructive chain rather than a direct application of an older overall main theorem. The final executable dependency audit is responsible for checking the complete compiled closures, including exclusion of prohibited old final endpoints or ruling shortcuts and of nonstandard axioms. Successful compilation alone would not establish those dependency claims.

## 8. Frozen source identifiers and outstanding verification

The following SHA-256 values identify the principal sources inspected for this report.

| Source | SHA-256 |
|---|---|
| `Conclusion.lean` | `5a2ab04a23d2385d27d3b7747bca8d31c0b6aee8df88db56cb54f4d57a37de5d` |
| `PreparedFamily.lean` | `1fffe656474e951b942c6157ca3bfefe2fd8b518840663bfce4a16275f75b483` |
| `PrunedComparison.lean` | `e2bb138b23a59a816671414c3185fd8d7fa299cb0d7666344735e806a83a6b6c` |
| `SupportedPruning.lean` | `92445fb25a3d5e412d6906c89d4f3be56416e2a8827e3e1cbcf2f294d3eec7f6` |
| `PreparationStatus.lean` | `919218c06f966478502912e8852ab26971ef8a4c04d37ea1868ef5e5db634b99` |
| `StageComparison.lean` | `61be61c96b884bf58ee699b034689a68b16ff88f65fa2fb5e913ce033dfd9639` |

No missing mathematical hypothesis or unclosed composition step was found in these sources. The remaining review action at the time of writing is to record the final frozen aggregate verifier's outcome: all required modules and endpoint paths, allowed axiom closures, absence of proof holes and unsafe declarations, unchanged baseline-source comparison, and the explicitly separated weak-plane gates. This report does not claim those checks have completed merely because the component builds and source review passed.
