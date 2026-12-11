# Fixed-return formalization: continuation status in Lean 4.36

## Scope and result

The continuation now connects the actual original-source advancing family to isolated ordinary crossings and to concrete, ball-localized physical resolutions. It also constructs the protected contraction, a separator for the complete cleared loops sharing the crossing, and an ambient shell exchange for complete explicitly described bumped traces.

**The complete unconditional fixed-return existence theorem is not assembled.** The supplied local geometry and finite-stage hypotheses still need a global construction. The selected actual resolutions also have not yet been passed through the clearing and shell machinery to obtain the final contradiction. A proved shell exchange engine is not, by itself, a completed application of the cone-comparison argument.

This report supersedes the progress assessment in [FIXED_RETURN_STATUS.md](FIXED_RETURN_STATUS.md), which remains unchanged as the historical first-pass report. The cumulative source is imported by [Intrexagon/FixedReturn.lean](Trexagon/Intrexagon/FixedReturn.lean). The public definitions of `AnalyticKnot`, `HasTrefoilHexagon`, `AmbientIsotopic`, and `AmbientIsotopicFixing` retain their original meanings.

### Frozen inventory

| Source inventory | Earlier pass | This continuation adds | Cumulative |
|---|---:|---:|---:|
| Mathematical modules | 13 | 20 | 33 |
| Source lines | 2,789 | 5,081 | 7,870 |
| Explicit public theorem declarations | 85 | 174 | 259 |

The cumulative source also contains 23 explicit private theorems. These source counts exclude the aggregate import and verification files. The checked environment contains 545 declarations owned by these modules, including private and generated declarations, and 389 public theorem constants. The latter includes generated constants and therefore differs from the 259 explicitly written public theorem declarations.

All 1,021 original project Lean files remain byte-for-byte unchanged. The per-file source counts and hashes are in [the frozen source inventory](evidence_round2_final/source-inventory.json).

Counts describe source and checked declarations, not a percentage of the manuscript proved. The exact declarations and dependency evidence belong to the final audit record linked below.

## 1. What the earlier pass already established

The foundational plane interface remains `AnchoredGoodCut K a f`: transversality at every original plane hit, but noncollinearity only for triples containing one of the distinguished return endpoints A or F. It does not silently strengthen the manuscript to the older globally good plane. `OriginalArcCut` records the ordered original points A,C,D,F and their proper chord crossing. [AnchoredGeometry.lean](Trexagon/Intrexagon/FixedReturn/AnchoredGeometry.lean) proves the original closure and crossing-frame consequences.

The cumulative cone-extraction endpoint `original_arc_cone_collision_supplies_hexagon` supplies a single positive scale bound before quantifying over the collision parameters. Its conclusion is the full public `HasTrefoilHexagon K`: original source vertices in cyclic order, an injective polygon map, and ambient isotopy to the explicit torus trefoil or its mirror. The reverse-oriented clearance result `early_arc_clears_late_cone_at_all_small_scales` is retained. These depend on the adapted recognition chain, not on an imported older final Intrexagon theorem. See [AnchoredRecognition.lean](Trexagon/Intrexagon/FixedReturn/AnchoredRecognition.lean) and [Recognition.lean](Trexagon/Intrexagon/FixedReturn/Recognition.lean).

The earlier actual restoration theorems remain available. In particular, `restore_supported_active_cut_relative` requires the active left endpoint C to lie in the anchored plane; it does not require every advancing D to lie there. Its private-region and supporting-halfspace hypotheses still require global supply. See [Support.lean](Trexagon/Intrexagon/FixedReturn/Support.lean) and [Restoration.lean](Trexagon/Intrexagon/FixedReturn/Restoration.lean).

## 2. An actual height parameterization of the original source

[HeightGraph.lean](Trexagon/Intrexagon/FixedReturn/HeightGraph.lean) constructs `heightCoordinates` from a strictly increasing linear height on a closed original source window. The construction proves surjectivity onto the height interval, forms the compact-to-Hausdorff inverse homeomorphism, and extends its inverse continuously by clipping.

`HeightCoordinates.graph_at`, `graph_height`, and `graph_image` identify the resulting graph with the original K. `inverse_hasDerivAt` and `graph_hasDerivAt` prove differentiability at an interior source point with nonzero height derivative. A larger source window surrounds the cut's first endpoint, so clipping does not introduce an artificial corner there. No analytic inverse is assumed.

The actual source-coordinate family `HeightCoordinates.advance` inherits the earlier divided-difference advancing-chord construction. `advance_zero_cut`, `advance_endpoints`, `advance_image`, and `advance_joint_continuous` establish the zero cut, fixed endpoints, exact chord-plus-original-suffix trace, and joint continuity in the original source variables. This closes the earlier gap between an abstract height graph and a prepared original curve window.

[RetainedFamily.lean](Trexagon/Intrexagon/FixedReturn/RetainedFamily.lean) adjoins the actual retained set and proves its exact range and continuity. Its sum-domain parameterization is a continuous trace cover; it is not claimed to be an injective parameterization of a circle. Repeated endpoint labels in that cover do not substitute for geometric intersection proofs.

## 3. Finite ordered stages and genuine regular motion

[OrderedChords.lean](Trexagon/Intrexagon/FixedReturn/OrderedChords.lean) defines `OrderedWindows`, `prefixTrace`, `stageTrace`, `fixedTrace`, and the finite stage-labelled collision sets. At stage i, all earlier windows have already become chords, the active endpoint advances through the ith original window, and AF remains the same return. Exact identities prove that the zero cut equals the preceding completed prefix and the final cut equals the next prefix. Only open source intervals are deleted, so shared boundary points remain retained.

[GraphFamilyMotion.lean](Trexagon/Intrexagon/FixedReturn/GraphFamilyMotion.lean) proves `height_graphs_nearby_ambient` and `height_graph_family_ambient`. The first starts with central clearance from a closed set; compactness supplies clearance for nearby displacement tracks. The second combines genuine local isotopies over a connected time interval. Both fix the specified closed obstacle and the two outside height half-spaces.

[OrderedMotion.lean](Trexagon/Intrexagon/FixedReturn/OrderedMotion.lean) applies these constructions to the actual stage. `PrivateStageGeometry` contains source-order, strict-height, nonzero-derivative, private-ball, and retained-safety conditions. It contains neither family continuity nor the desired ambient isotopy. `regular_stage_motion_of_private_geometry` constructs relative ambient motion at each noncollision, fixing the complete `fixedTrace`, including AF.

`OrderedWindows.exists_ordinary_change_of_private_stages` then selects an isolated ordinary collision and constant opposite knot statuses on its two sides. It handles both initial/final orientations: unknot to non-unknot and non-unknot to unknot. [OrderedSweep.lean](Trexagon/Intrexagon/FixedReturn/OrderedSweep.lean) also exposes `first_ordinary_gain`, `first_ordinary_change`, and the ordered selection theorems. Its clipped extension proves the full-neighborhood motion condition from the correct relative neighborhood at a window boundary; it does not assume valid stage geometry outside the window.

## 4. Weak-plane corners and actual attachments

[AnchoredCorner.lean](Trexagon/Intrexagon/FixedReturn/AnchoredCorner.lean) proves `corner_incidence_supplies_hexagon` using the anchored plane and the existing constructive recognition machinery. [CornerClearance.lean](Trexagon/Intrexagon/FixedReturn/CornerClearance.lean) extends this to closed corners, including boundary cases, through `closed_corner_collision_supplies_hexagon`.

A contact on CD is handled by an actual attachment exclusion. The proof does not invoke noncollinearity for an arbitrary unanchored triple C,D,s. Under `¬HasTrefoilHexagon K`, the results `retained_cone_misses_late_triangle` and `late_cone_misses_early_triangle` provide the two opposite corner clearances.

Those attachment premises are now discharged for actual private stages. [StageAttachments.lean](Trexagon/Intrexagon/FixedReturn/StageAttachments.lean) proves `PrivateStageGeometry.retained_early_active_attachment` and `original_late_active_attachment`: retained early originals can meet CD only at C, and the complete untouched late original arc can meet it only at D. The proof combines the private ball, strict height order, original return regularity, and protection of the fixed stage. `early_late_corner_clearance` applies the weak-plane corner theorems to these derived attachments.

## 5. Explicit protected contraction and complete cleared loops

[ProtectedContraction.lean](Trexagon/Intrexagon/FixedReturn/ProtectedContraction.lean) constructs the cutoff and the ambient motion, including compact support and a quantitative Lipschitz bound. `protected_contraction_motion` proves the global formula

\[
H_t(Y)=Y+t\varepsilon\chi(Y)(M-Y).
\]

It proves continuity jointly in time and position for both maps and inverses, starts at the identity, fixes the protected closed set pointwise, and is stationary outside a bounded region. The cutoff may vanish or approach zero; no fictitious positive lower bound is imposed.

[ConeComparison.lean](Trexagon/Intrexagon/FixedReturn/ConeComparison.lean) packages the protected set as the untouched late arc, earlier chords, both closed corner triangles, and a closed crossing neighborhood. `clear_actual_early_loop` gives an actual `AmbientIsotopicFixing` from the retained early loop with its two corner arms to `contractedEarlyTrace`. It proves that the cleared early loop and the full late cone meet only at the original crossing point.

Earlier chords remain separate from retained original pieces. Their clearance from the late cone and triangle is still an explicit geometric input; the proof does not apply an original-arc extraction theorem to artificial chord interiors.

## 6. A full separator with a prescribed transverse direction

[PrescribedSeparator.lean](Trexagon/Intrexagon/FixedReturn/PrescribedSeparator.lean) constructs a positive radial separator with a prescribed planar cap despite the shared crossing point. Its compactness arguments extend local and axial inequalities to an angular neighborhood. `separator_shell_is_local` makes a sufficiently thin shell meet the traces only inside that cap.

The combined endpoint [ClearedSeparator.lean](Trexagon/Intrexagon/FixedReturn/ClearedSeparator.lean), `cleared_loop_has_flat_separator`, includes the actual clearing isotopy and both complete corner-connected loops. Given a prescribed transverse bump direction N, it constructs a separator height h satisfying

\[
h(N)=0,\quad h(X-F)=1,\quad h(D-F)=0,\quad h(C-F)>1.
\]

The resulting homeomorphism J sends F to zero, the late loop except X inside the unit ball, and the cleared early loop except X outside the closed unit ball. On a physical cap around X it proves `‖J Y‖ = h(Y-F)`, and it preserves positive radial scaling about F. The cap radius is bounded by the initial protected crossing radius. Thus the cap lies where the clearing isotopy is fixed. `crossing_ball_of_attachments` constructs the initial protected ball from compactness and the actual attachment conditions.

This is stronger than a separator for disjoint remote pieces. It is still conditional on the displayed earlier-chord protection and the absence of an inscribed trefoil.

## 7. Actual source resolutions inside any crossing ball

[PhysicalResolution.lean](Trexagon/Intrexagon/FixedReturn/PhysicalResolution.lean) constructs analytic projected fractions and separation in a prescribed independent frame. A normalized Euclidean plane-normal direction is available through `exists_normal_direction` and `ChordReturnCollision.normal_projected_crossing`. For an arbitrary private height, [OriginalResolution.lean](Trexagon/Intrexagon/FixedReturn/OriginalResolution.lean) constructs a height-preserving transverse direction through `horizontal_transverse_direction`; that adjusted direction is not asserted to be perpendicular to the plane.

The explicit repaired family is

\[
\operatorname{advancingChord}_d(x)
 +[z(d_*)-z(d)]\chi(x)N.
\]

Its continuity and height identity are proved from the formula. Projected-crossing uniqueness and a unit plateau keep its return separation equal to the nonzero starting value. The original suffix is unchanged. `normalRepair_localized_nearby_ambient` constructs the continuous profile, with values in [0,1] and prescribed local support, and derives nearby remote clearance from central clearance. It concludes an actual relative ambient isotopy.

The source adapter composes the analytic fractions with the constructed continuous height inverse. Eventual scalar continuity suffices; analytic regularity of that inverse is not assumed. `normal_separation_hasDerivAt` proves

\[
z'(d_0)=\lambda(d_0)G.normal(K'(d_0))\ne0,
\]

and `normal_separation_eventually_ne` covers every sufficiently nearby noncentral source parameter.

[ResolutionBall.lean](Trexagon/Intrexagon/FixedReturn/ResolutionBall.lean) chooses a support interval and amplitude bound for any prescribed Euclidean ball. Both the changed original points and their bumped images stay inside it. `normal_bump_trace_outside_ball` proves exact trace equality outside that ball.

`HeightCoordinates.actual_crossing_ball_resolutions` combines these facts for the original K, fixing the retained set and the full return. [StageResolution.lean](Trexagon/Intrexagon/FixedReturn/StageResolution.lean) specializes it to the actual ordered stage: `PrivateStageGeometry.actual_stage_crossing_ball_resolutions` discharges remote clearance using the private ball and retained coverage. Its profile support lies strictly inside the active chord prefix, and the actual displaced crossing point `X+amp • N` belongs to each resolution trace.

## 8. Selected opposite signs and opposite knot statuses

[SelectedResolutions.lean](Trexagon/Intrexagon/FixedReturn/SelectedResolutions.lean) proves `OrderedWindows.exists_selected_opposite_resolutions`. It chooses the ordered stage and collision before the crossing-ball radius. For each positive prescribed radius, it constructs two nearby original source parameters, a common profile and direction, and two amplitudes with negative product. The resulting concrete resolutions have opposite `IsUnknot` statuses.

Those statuses are transported through the proved ambient comparisons with the two nearby stage traces. They are not fields assumed of a resolution model. Both resolutions agree exactly with the singular central stage outside the prescribed ball, and both comparisons fix the full actual fixed-stage trace.

A quantifier issue remains explicit: the exported statement has the form **selected crossing, then `∀ δ > 0, ∃ N, χ, …`**. It does not yet export a single N chosen before every separator cap and radius. The generic source-localized theorem accepts a fixed N, so the underlying pieces support that ordering, but the required uniform selected wrapper has not been assembled.

## 9. Explicit shell exchange for complete trace formulas

[ShellResolution.lean](Trexagon/Intrexagon/FixedReturn/ShellResolution.lean) uses the literal cap curve

\[
\gamma_b(r)=X+(r-1)V+b(r)N,\qquad h(V)=1,\ h(N)=0.
\]

The flat-cap equation gives `‖J(γ_b(r))‖=r`. `flat_cap_radial_profile` constructs its continuous unit directions by normalization. Plane transversality, distinct crossing lines, and `b(1)≠0` prove avoidance of the complete return ray. `capChordDirection` and `flatCapCurve_chord_formula` relate this curve to the actual straight CD chord.

`flat_shell_bumps_ambient` applies the previously proved radial isotopy and conjugates it by J. It fixes the shell boundaries, the entire shell exterior, and the full return ray. [ShellTraceExchange.lean](Trexagon/Intrexagon/FixedReturn/ShellTraceExchange.lean) proves the exact full-chord split and uses thin-shell localization to force the remote remainder and outside chord portions into the fixed region. `flat_shell_full_bumps_ambient` concludes ambient equivalence of both complete explicit resolved traces, deriving boundary agreement from profile support.

These are genuine homeomorphism laws: every time slice is a bundled homeomorphism, the forward maps and inverses are jointly continuous, time zero is the identity, the prescribed points are fixed throughout, and time one has the proved image. Neither a mere endpoint homeomorphism nor continuity of the curve alone is presented as ambient isotopy.

## 10. Remaining assembly and global supply

The remaining local application must convert the selected physical profile into the separator-radius profile, prove the exact affine trace identities, and choose cap and shell bounds so the entire two shell curves stay in the flat cap and the profiles vanish at and outside its boundaries. It must identify the actual cleared remote remainder and transport the resolution traces through the clearing isotopy. The prescribed-direction quantifier ordering described above must be exported before choosing the cap and the final crossing radius. Only then can the shell equivalence contradict the selected opposite knot statuses.

The remaining global construction must supply, from an arbitrary knotted analytic K:

- A fixed return endpoint F and ordered private windows with the required primitive geometry and opposite initial/final shortcut statuses.
- The anchored cutting-plane supply, appropriate left-endpoint hits, and final-chord noncollision.
- Protection of earlier unsupported-window chords from the later cones and corner triangles. Regular-stage safety alone is not this stronger cone protection.
- The final composition with supported restoration and cone extraction, concluding the unchanged public `HasTrefoilHexagon` predicate.

The local theorems substantially reduce these obligations, but none of the structures supplying that geometry should be mistaken for an existence proof of the global preparation.

## 11. Verification and reproduction

The pin remains Lean **4.36.0** and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Compiler recovery and dependency provenance are recorded in [environment/RECOVERY.md](environment/RECOVERY.md). The matching compiled Mathlib cache is reused; this is not a claim of independently rebuilding all of Mathlib from source.

**The final combined verification passed in 116.7 seconds.** The run built the aggregate with the pinned compiler, verified all nine dependency source revisions and clean checkouts, and checked every mathematical module in the source inventory. All 1,061 hashed project source/configuration files remained unchanged during the run.

| Final verification check | Result |
|---|---|
| Mathematical module coverage | 33 of 33 modules |
| Checked owned declarations | 545, including private and generated declarations |
| Public theorem constants | 389, including generated constants |
| Actual declaration dependency closure | 51,506 constants |
| Imported project modules | 206 |
| Project modules in actual declaration dependencies | 110 |
| Endpoint dependency checks | 60 passed |
| Endpoints excluding the older global `GoodCut` type | 57 passed |
| Custom axioms, `sorryAx`, unsafe/partial dependencies | None in the audited declarations and their closure |
| Forbidden older final proof dependencies | None |
| Positive control | Accepted |
| Deliberately invalid `False := True.intro` control | Rejected for the expected type mismatch |
| Protected public definitions and original-source comparison | Unchanged |

The only axiom dependencies reported are `propext`, `Classical.choice`, and `Quot.sound`. The machine-readable verdict explicitly records `whole_fixed_return_theorem_completed: false`. The audit establishes the checked component statements and their dependency restrictions, not the remaining unconditional theorem.

The authoritative current result is [evidence_round2_final/verification-result.json](evidence_round2_final/verification-result.json), with its [checked declaration audit](evidence_round2_final/checked-declaration-audit.json). Development evidence is retained separately, including [physical construction](verification/physical_lake_build.log), [ball locality](verification/resolution_ball_lake_build.log), [shell exchange](verification/shell_trace_lake_build.log), and the [semantic review](evidence_round2/audit-semantic-review.md). Preliminary runs during active editing are not frozen-source release certificates.

[verify_fixed_return.py](verify_fixed_return.py) discovers every fixed-return module, checks aggregate coverage, performs a dependency-aware build, audits checked public/private/generated declarations and actual proof dependencies, checks protected public-source hashes, and runs positive and deliberately invalid proof controls. The audit checks new axioms, unsafe/partial definitions, nonstandard foundation dependencies, forbidden older final endpoints, and selected weak-plane dependency exclusions. The accepted foundation set is `propext`, `Classical.choice`, and `Quot.sound`.

To reproduce with the pinned compiler and dependency manifest:

```sh
cd Trexagon
lake exe cache get
lake build +Intrexagon.FixedReturn:olean
cd ..
python3 verify_fixed_return.py --output verification_run
```

If the compiler is outside PATH, add `--lean-bin /absolute/path/to/lean-4.36.0-linux/bin`. The deliberately invalid proof must fail for its intended type error, not because an import is unavailable. Successful kernel checking establishes the stated deductions; the remaining geometric supply and local application listed above remain mathematical work.
