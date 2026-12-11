# Independent review of the Lean 4.36 original-arc endpoint

## Result and scope

The reviewed public endpoint is `Trefoil.Intrexagon.hasTrefoilHexagon_of_knotted`, with the wrapper `Trefoil.Intrexagon.mainClaim : MainClaim`. Its only explicit mathematical inputs are an `AnalyticKnot K` and `¬ IsUnknot (range K.curve)`. The final source does not leave availability, contact order, source windows, clearance, graph restoration, admissible return centers, or an essential crossing as free hypotheses.

I found no unresolved semantic mismatch in the reviewed composition. This is an independent review of the final endpoint's assembly relative to its author; the reviewer implemented several availability and restoration components. It is not an independent rederivation of every existing project theorem reused by the proof.

The observed individual endpoint compilation passed. This note does not substitute for the root agent's separate final Lake build and transitive dependency gate, which were running when the review was prepared. Exact observed compiler artifacts and reviewed source hashes appear below.

## Exact theorem scope

The public endpoint reads:

```lean
theorem hasTrefoilHexagon_of_knotted (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) : HasTrefoilHexagon K

theorem mainClaim : MainClaim := hasTrefoilHexagon_of_knotted
```

`HasTrefoilHexagon` is the existing definition in `Trefoil/Statement.lean`. It asserts the existence of six real source parameters, strictly increasing and each in `[0,1)`, such that the polygon formed from their original curve values is injectively parametrized and ambient isotopic to one of the two `torusTrefoil` models. The final result is therefore the full embedded six-original-vertex trefoil statement.

`AnalyticKnot` is the existing project structure: a 1-periodic analytic curve in real Euclidean 3-space, nonzero derivative at every source parameter, and injectivity on `[0,1)`. The endpoint is about that stated class of analytic knots. It does not silently quantify over arbitrary continuous knots.

The proof is a classical existence proof. Its use of `Classical.choice` and contradiction does not provide an executable numerical procedure for finding the six source parameters.

## Discharge of the substantive interfaces

| Interface | Where the final proof obtains it |
|---|---|
| Nonplanarity | `nonplanar_of_knotted K knotted` |
| Exposed anchor, source fans, original physical contact, prepared events at every spatial scale | `prepared_loss_at_all_scales K knotted` |
| Exceptional return centers | A countable exceptional set is constructed in the preparation theorem; every chosen cutting plane avoids it |
| Admissibility of the actual current terminal center | `CutPlanesAvoid.crossing_center_not_mem` is applied to the actual marked crossing event, then the previously constructed center theorem gives countability of obstructed secants |
| Fixed original source windows and a full positive radial chart | `contact_windows_exist K turn` constructs the chart, interval radius, preserved source/depth comparisons, and terminal neighborhood |
| Cut endpoints strictly inside those windows | `localized_cuts_in_windows`, with its scale selected before the event is chosen |
| Actual local graph coordinates and support control | `SourceCutGraphs` is returned by `prepared_loss_at_all_scales`; `GraphCutData` retains monotone height, arc bounds, support, and retained-point control |
| Later cut tracks missing the actual return | `SourceOrderedPrivateCuts`, proved by choosing later rooms away from every recorded earlier-source return |
| Unavailable earlier cut tracks missing the return | Projected separation, lifting to a nonzero supporting plane, strict endpoint positivity from the good plane, and complete interpolation-track clearance |
| Availability of the focus interval | `OriginalArcCut.available` uses the actual original endpoint chord, both good-plane endpoint frames, and strict containment in the fixed source window |
| Availability of every retained earlier interval | Its projected hull membership is converted by `available_of_hull_at_regular_return`; contact-free return and strict depth bounds are supplied by the prepared event and fixed windows |
| Required physical station order | `available_contacts_order` under the local contradiction hypothesis `noHexagon`, followed by `before_late_contacts_of_station_order` |
| One restoration for all selected cuts | `restore_selected_unavailable` constructs the finite set and its actual homeomorphism from the graph data and track-clearance theorems |
| Uniform fixed neighborhood of the whole return | Each local restoration fixes a positive thickening; finite composition preserves a common neighborhood |
| Clearance of the remaining compact spectator union | `uniform_scale_for_restored_trace_hexagon` uses `common_late_cone_clearance`, then finite chord compactness and room inclusions |
| Essentiality at the final contradiction | The same original event `E` is retained; the separating sphere is pulled back through restoration before `Event.no_crossing_isotopy` is used |

## Quantifier and selection order

The order in `IntrexagonNewApproach436.lean` is mathematically important and is correct in the reviewed source:

1. Preparation chooses the original anchor and physical return and supplies prepared events at every positive scale.
2. `ContactWindows` fixes one family of original source intervals, one full radial chart, and a terminal neighborhood.
3. The cone budget and the cut-containment budget are chosen before auxiliary cuts are selected.
4. The proof selects the minimum of those two budgets and the terminal radius, then requests a prepared event at that scale.
5. The actual marked crossing chart and its original good-plane cut are extracted from that event.
6. The retained spectator set is selected using hull membership at the actual terminal point.
7. The restoration and the station-order conclusion are derived for that selected set.
8. The preselected cone budget is applied, and the resulting sphere contradicts the unchanged event's knot-type transition.

The cone budget is uniform over all relevant pairs of physical contacts. Although the subset retained by availability depends on the chosen event, no new smallness constant is selected after seeing that subset. This avoids the order-of-choice problem that a merely pointwise clearance argument would leave.

The named physical focus returned during preparation need not be identified with the independently extracted marked-chart focus in order to apply these budgets: both the window and cone statements are uniform over all physical sites. The final source correctly obtains physical membership of `C.i` from `localized.sites`.

## Checks of the mathematical bridges

### Original arc availability

The planar reverse implication proves a continuous angular lift, angular range greater than π, and a chord with both source endpoints strictly interior and avoiding any finite source set. The angular critical set is then proved finite for an analytic projected arc. Finiteness is not an additional hypothesis. The interior-hull hypothesis rules out the identically radial case.

The forward implication uses a supporting functional and endpoint transversality. Full-dimensionality of the projected hull is obtained from knot nonplanarity in a full radial chart. The 3-dimensional lift uses positive depths and the strict upper depth bound by the actual return endpoint; those inequalities place the lifted intersection on the open return. Its two endpoints remain original source points, with both required 3-dimensional linear-independence statements.

### Unavailable earlier cuts

The strict containment of the auxiliary cut endpoints in a larger fixed original source interval is essential. It allows the local minimum argument for the supporting functional. The final proof supplies this containment through `localized_cuts_in_windows`; it does not try to apply that minimum argument at endpoints of the supporting interval itself.

The supporting plane is nonzero and contains both return endpoints. If both auxiliary cut endpoints lay in the plane, the good-plane derivative and endpoint directions would form a spanning frame annihilated by the supporting functional, a contradiction. The graph interpolation consequently misses the entire closed return, including its endpoints. Contact-free original-source clearance is separately established.

### Finite restoration and the actual event

The finite selected set is exactly `sites.erase focus` minus the earlier hull-available sites. Thus all later cuts and all unavailable earlier cuts are restored; the focus is not restored. Distinct private rooms ensure each local homeomorphism fixes every other selected original arc and chord.

The assembled map sends the actual late edited source into the original late arc, and the actual early edited source into the original early arc together with exactly the unrestored earlier chords. The focus room is fixed pointwise. The whole return is fixed on a neighborhood, which is sufficient for preserving the transverse sphere-level data when the sphere is pulled back. No new event or new essentiality assumption is introduced after restoration.

### Changing the return and six original vertices

The order theorem constructs any contradiction hexagon through the complete reversed-chords lemma. Its coplanar chord-plane case is implemented, rather than excluded by a generic-position hypothesis. All perturbed vertices remain samples of the original curve. The changed-return branch uses the original source point `b-1` as the cyclically equivalent center and chooses a nearby original source endpoint; the source span remains less than one period.

The final geometric recognition path ends in `hasHexagon_of_chamberSamples`, followed by the existing polygon and cyclic-source-order theorems. The temporary chamber-sign conclusion is converted into polygon injectivity, ambient isotopy to a trefoil, and six increasing original source parameters in `[0,1)`.

Countability of obstructed secants, rather than finiteness, is used for the nearby endpoint choice. This is an explicit proved sufficient replacement: the complement of a countable real set is dense, and the desired source, depth, and hull conditions are open near the original endpoint. The final endpoint does not assume countability at an arbitrary center; preparation proves it for the actual center selected by the event.

## Axiom check performed during this review

`AuditNewInterfaces436.lean` was compiled under the pinned Lean 4.36 toolchain. It queried the following eight declarations:

- `Trefoil.Intrexagon.Availability.interior_hull_iff_transverse_chord`
- `Trefoil.Intrexagon.Availability.projected_knot_hull_interior_nonempty`
- `Trefoil.OneHole.Extraction.restore_selected_unavailable`
- `Trefoil.OneHole.Extraction.uniform_scale_for_restored_trace_hexagon`
- `Intrexagon.ContactOrder.available_contacts_order`
- `Intrexagon.ContactOrder.available_iff_hull_at_regular_return`
- `Intrexagon.ReversedChords.hexagon_of_two_reversed_chords`
- `Trefoil.Intrexagon.prepared_loss_at_all_scales`

Every reported dependency list was exactly the standard classical Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. None reported `sorryAx` or a project-specific axiom. No `sorry`, `admit`, explicit `axiom`, `unsafe`, or `native_decide` was found in the new availability, restoration, contact-order, or reversed-chord sources inspected for this review.

The final global endpoint's complete transitive declaration audit and aggregate Lake build belong to the root agent's separate final gate. The present source review found no call in the final proof to an older theorem asserting `MainClaim`; it follows the newly constructed prepared-event, availability, contact-order, restoration, and original-arc cone route. Existing formally proved geometric recognition and topological comparison lemmas are reused.

## Observed compiler evidence

The following artifacts existed when this review was saved. For every row, the stored source snapshot was byte-identical to the current reviewed source. These are actual compiler records, not estimates of verification status.

| Module | Result | Seconds | Compiler log | Result record |
|---|---:|---:|---|---|
| `IntrexagonNewApproach436` | passed, exit 0 | 2.952 | [compiler.log](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/evidence/new-modules/IntrexagonNewApproach436-20261206T091702.612703Z/compiler.log) | [result.json](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/evidence/new-modules/IntrexagonNewApproach436-20261206T091702.612703Z/result.json) |
| `IntrexagonAvailability436` | passed, exit 0 | 4.188 | [compiler.log](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/evidence/new-modules/IntrexagonAvailability436-20261206T090306.173082Z/compiler.log) | [result.json](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/evidence/new-modules/IntrexagonAvailability436-20261206T090306.173082Z/result.json) |
| `IntrexagonRelativeGraph436` | passed, exit 0 | 3.245 | [compiler.log](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/evidence/new-modules/IntrexagonRelativeGraph436-20261206T084609.929927Z/compiler.log) | [result.json](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/evidence/new-modules/IntrexagonRelativeGraph436-20261206T084609.929927Z/result.json) |
| `IntrexagonFiniteRestoration436` | passed, exit 0 | 2.663 | [compiler.log](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/evidence/new-modules/IntrexagonFiniteRestoration436-20261206T090504.268580Z/compiler.log) | [result.json](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/evidence/new-modules/IntrexagonFiniteRestoration436-20261206T090504.268580Z/result.json) |
| `IntrexagonAssembleRestoration436` | passed, exit 0 | 3.508 | [compiler.log](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/evidence/new-modules/IntrexagonAssembleRestoration436-20261206T090936.986353Z/compiler.log) | [result.json](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/evidence/new-modules/IntrexagonAssembleRestoration436-20261206T090936.986353Z/result.json) |
| `IntrexagonUnavailableRestoration436` | passed, exit 0 | 3.121 | [compiler.log](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/evidence/new-modules/IntrexagonUnavailableRestoration436-20261206T091051.947701Z/compiler.log) | [result.json](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/evidence/new-modules/IntrexagonUnavailableRestoration436-20261206T091051.947701Z/result.json) |
| `IntrexagonSelectedRestoration436` | passed, exit 0 | 3.375 | [compiler.log](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/evidence/new-modules/IntrexagonSelectedRestoration436-20261206T091623.021686Z/compiler.log) | [result.json](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/evidence/new-modules/IntrexagonSelectedRestoration436-20261206T091623.021686Z/result.json) |
| `IntrexagonContactOrder436` | passed, exit 0 | 5.398 | [compiler.log](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/evidence/new-modules/IntrexagonContactOrder436-20261206T091506.707168Z/compiler.log) | [result.json](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/evidence/new-modules/IntrexagonContactOrder436-20261206T091506.707168Z/result.json) |
| `AuditNewInterfaces436` | passed, exit 0 | 2.995 | [compiler.log](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/evidence/new-modules/AuditNewInterfaces436-20261206T091700.007577Z/compiler.log) | [result.json](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/evidence/new-modules/AuditNewInterfaces436-20261206T091700.007577Z/result.json) |

## Exact reviewed source hashes

The hashes below identify the reviewed source snapshot. The review covers the stated interfaces and their relevant implementation portions, not a claim of line-by-line reproof of every listed baseline file. A machine-readable copy is saved alongside this note as `independent_review_sources.json`.

| Source | SHA-256 |
|---|---|
| [IntrexagonNewApproach436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonNewApproach436.lean) | `71027616d485e1d9f94a6366357c502653fb9f0abe560b466638c46ad4ac631a` |
| [IntrexagonContactWindows436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonContactWindows436.lean) | `04c868f3b8212618b30df24845b0d0435ae670bc9e211741d078e0ebe08be763` |
| [IntrexagonContactOrder436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonContactOrder436.lean) | `1b5a6350f4578052c4866fef72de5c56661a556a1fa712ef6ca9de1cbb6f62a6` |
| [IntrexagonAvailability436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonAvailability436.lean) | `72b97c30b6291a5390dc5e31e08733f0ab55f171e1392d481efc9a9e6fc2fca4` |
| [IntrexagonPreparedEvent436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonPreparedEvent436.lean) | `d87893a72f89e50101193fc9a9d979765898fdb202a70aa410a14635b9a9a1bc` |
| [IntrexagonGraphCutData436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonGraphCutData436.lean) | `aa87ae80b94f99e0320d1743f0e49b3035d389312a3224bec86802c1ffa7d633` |
| [IntrexagonRelativeGraph436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonRelativeGraph436.lean) | `5f7acafc4c13f3eae79a7a04adf153ee3bd8d8dc9816d6a9808a2b9deeed5e9b` |
| [IntrexagonFiniteRestoration436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonFiniteRestoration436.lean) | `b5c82ff17ebe927c663f50cfaa151db901231948c6e921c4bc1c33f7a2237187` |
| [IntrexagonAssembleRestoration436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonAssembleRestoration436.lean) | `d858d791e280fe4c025962158413b2d5b20fa60874673c8d970a517de2a97911` |
| [IntrexagonUnavailableRestoration436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonUnavailableRestoration436.lean) | `268069bc0cc1370e5c7b7c4fc99ac3918f22cc0bc790d1503ce20cf64ddab383` |
| [IntrexagonSelectedRestoration436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonSelectedRestoration436.lean) | `57ac6c177e85a3271086d05f8897e518bdd4151624b784e5146840cf529d0363` |
| [IntrexagonEventRestoration436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonEventRestoration436.lean) | `423a5e22664e9b7ef6447031ded29095df963fcda72d2beb49405bf6f89be0ac` |
| [IntrexagonReversedChords436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonReversedChords436.lean) | `2e4af91c92fa74f0ddf139c01d76a9c37d9438c074e2c148000747e481654ac4` |
| [IntrexagonConeBudget436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonConeBudget436.lean) | `9d6181b2e5506ab8ab80af2b4d8f89efdb91c50af5db35c014d369b9ffc147b0` |
| [IntrexagonOrderedCone436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonOrderedCone436.lean) | `6b078cb54fabd2130f485a9b4fbcf628cb8f5f3cef1158d151af93275a262e43` |
| [IntrexagonOriginalArcCone436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonOriginalArcCone436.lean) | `f6950aa99f6b52ddab2fb4841c96f225a16248e6a1f9639566d8ab12ad2b752b` |
| [IntrexagonSingleCrossing436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonSingleCrossing436.lean) | `7ed368bbe12e8f0f3c9ef114081b7a60b4bcd51d13951438c53e584d3cbb5d3b` |
| [IntrexagonSecantCenters436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonSecantCenters436.lean) | `f7b1d796ca2ac8d3164705497a50a58dcde8aa4cdf50d2c24af85d00e047fd8d` |
| [IntrexagonCenterPlanes436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonCenterPlanes436.lean) | `24f77f86844106fd30e5008648df4d2deda3a916b615164eefbc4e5d69dc6960` |
| [IntrexagonCenterSelection436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/IntrexagonCenterSelection436.lean) | `4ada8fa11d497d230ccd99ced802a1caeebf5912ceb87ffd35519be6f5a4e90d` |
| [Trefoil/Statement.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/Trefoil/Statement.lean) | `2eb334de7e177eabeaca722a89af89b5a73e9ca8b85a50badb635bdaf85a47d4` |
| [TrexagonDirectSamplingEndpoint.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/TrexagonDirectSamplingEndpoint.lean) | `3acc1718012fcf31b37048aa150a8d9641c372cffcef4907c8b11d015c3c9f90` |
| [TrexagonDirectSamplingPolygon.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/TrexagonDirectSamplingPolygon.lean) | `93bace1352c4fffe089f08ff98b2f73b81b6734ae0c621c5e0a2818206b80e70` |
| [CyclicSourceOrder.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/CyclicSourceOrder.lean) | `3693ea41bbed9cf9aab7d4ff4503123eb46da5dbebc01a1cf678eb7237dae288` |
| [AuditNewInterfaces436.lean](sandbox:/workspace/scratch/4bf4d54cda61/lean_pass436/Trexagon/AuditNewInterfaces436.lean) | `c505d14b7f59051a5cad9591761450a9b0db8b05574a7d57974c5dc3afca767e` |

## Outstanding findings

No mathematical blocker or unmatched hypothesis was found in the reviewed final composition. No theorem source was changed during this final review. Remaining release verification is the root agent's aggregate build and endpoint dependency gate, whose result should be reported from its own recorded output.
