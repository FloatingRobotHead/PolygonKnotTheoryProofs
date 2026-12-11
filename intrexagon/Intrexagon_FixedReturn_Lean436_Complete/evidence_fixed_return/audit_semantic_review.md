# Independent review of the fixed-return additions

## Verdict

The thirteen mathematical modules pass the combined checked-declaration and proof-dependency audit on Lean 4.36.0. They prove substantive geometric and ambient-isotopy results under explicit hypotheses, including the manuscript's weaker anchored plane condition. They do not yet prove the complete fixed-return argument or a new unconditional `MainClaim`.

The final audit covers eleven `Intrexagon.FixedReturn` modules and the two reused three-piercing modules. These files contain 2,789 source lines, 85 source-declared public theorems and 11 private theorems. Three of the public theorems are in the two reused recognition files. The source inventory is recorded in `audit-source-inventory.json`.

## Exact verification scope

The final run is recorded in [audit-release.json](sandbox:/workspace/scratch/2b95c89360f4/work/fixed_return/evidence_fixed_return/audit-release.json) and [audit-release.log](sandbox:/workspace/scratch/2b95c89360f4/work/fixed_return/evidence_fixed_return/audit-release.log). It exited zero after 42.478 seconds and emitted exactly one `FIXED_RETURN_AUDIT_PASS` marker. All recorded source hashes were unchanged during the run.

The executable audit reads `env.checked.get`, selects declarations by their actual owning module, and recursively follows `getUsedConstantsAsSet` through both types and values. It checks private and generated declarations as well as the public statements. It does not infer proof dependencies from imports or rely solely on precomputed axiom metadata. An incomplete traversal, a missing declaration, or exceeding the explicit traversal budget is an error.

| Checked quantity | Result |
|---|---:|
| Mathematical modules | 13 |
| Checked declarations owned by those modules | 183 |
| Public checked theorem constants, including generated lemmas | 123 |
| Constants in their combined actual dependency closure | 50,821 |
| Project modules appearing in that proof closure | 83 |
| New axiom, unsafe, or partial declarations | 0 |
| Forbidden old endpoint or cone-conclusion dependencies | 0 |
| Separately inspected endpoint closures | 19 |
| Endpoint closures also excluding the old global `GoodCut` type | 16 |

The entire dependency closure has only `propext`, `Classical.choice`, and `Quot.sound` as axioms. It contains no `sorryAx`, unsafe dependency, or partial dependency. The 123 checked public theorem constants include generated constructor, injection and equation lemmas; the mathematical source declares 85 public theorems.

The forbidden dependency checks include the old `Trefoil.Intrexagon` final claims, the earlier direct/prepared/ruling conclusions, and the old full-`GoodCut` cone-extraction and cone-clearance conclusions. Positive dependency paths also verify intended reuse of the chamber classification, the actual graph-motion construction, the local source-crossing calculation, and the radial separating-homeomorphism theorem. The compatibility adapters named `ofGoodCut` intentionally accept the stronger historical record; they are not used by the sixteen checked weak-plane endpoint closures.

The runtime is Lean 4.36.0 at compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, with Mathlib pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. This audit follows fresh project-module compilation. It is not a second independent kernel implementation or a complete rebuild of Mathlib from source.

## Mathematical review

### Original predicates and the anchored plane condition

`Trefoil/Statement.lean` and `Trefoil/Ambient.lean` are byte-identical to the retrieved NewApproach source archive. Thus `AnalyticKnot`, `HasTrefoilHexagon`, `AmbientIsotopic` and `AmbientIsotopicFixing` retain their original meanings. In particular, the hexagon conclusion requires ordered original vertices, polygon-map injectivity and an actual ambient isotopy to the displayed torus trefoil or its mirror.

`AnchoredGoodCut` has transverse intersections with the original knot and excludes collinear triples only when one point is a return endpoint. Its point-anchor and reanchoring lemmas handle different periodic parameter representatives of the same original point. The new `OriginalArcCut` record contains source order, plane hits and a proper crossing. The disjointness of the two original closed arcs, simple closures and independent crossing frame are proved from those data.

### Three piercings and uniform original-arc extraction

`Recognition` expresses a piercing with strictly positive segment and triangle coefficients plus a transverse, nondegenerate frame. Its conclusion is the actual embedded trefoil polygon, obtained through the existing proved chamber classification. Cyclic source-order normalization supplies the public `[0,1)` parameter convention. There is no assumed knot-type conclusion in the incidence hypotheses.

`AnchoredConeGeometry` and `AnchoredRecognition` prove one bound `δ > 0` that works for every positive contraction scale below it. A collision involving the original source arcs yields an original inscribed trefoil; under `¬HasTrefoilHexagon`, all such sufficiently small collisions are excluded. The proof adapts existing local source-resolution and chamber arguments. It does not invoke the old global theorem or the old full-`GoodCut` cone theorem. Its final existence conclusion matches the manuscript's cone-extraction purpose, though the internal local vertex-perturbation argument reuses the prior recognition route.

These endpoints concern original arcs. They do not silently replace those arcs by arbitrary earlier edited paths.

### Supported restoration

`Restoration` proves graph-interpolation clearance and constructs relative ambient motions from supporting halfspaces. `Support` supplies the closer match to the manuscript's active replacement: only its fixed first endpoint `C` must lie in the good plane `AFC`; the advancing endpoint `D` need not lie there. The proof makes the supporting height strictly positive at `C` using the independent frame formed by its tangent and the two anchored secant directions.

The ambient-isotopy conclusion is genuine. Forward and inverse maps are jointly continuous, and a positive neighborhood of the complete fixed return remains fixed. The retained trace must satisfy explicit spatial bounds: it lies outside the motion ball, outside its height slab, or inside the protected return neighborhood. The theorem does not assume the desired isotopy, but a whole-knot application still has to establish those geometric bounds.

### Advancing chords and actual analytic crossing fractions

`AdvancingChord` constructs the literal chord-prefix/original-suffix family, proves joint continuity including the zero cut, fixes the window endpoints, identifies the exact image, and proves injectivity when the parameter is the graph's height coordinate. It is a local graph-window result. Reparameterizing an original source window by height and gluing all retained pieces into a complete family remains an assembly step.

`ChordCollisions` keeps both return endpoints fixed. It proves compact collision sets finite, collisions isolated, the moving-endpoint tangent transverse, and nearby projected intersections unique. Its scalar derivative and sign-change theorems initially take a differentiable positive fraction function as input.

`ProjectedCrossing` supplies that missing input: explicit analytic chord fraction, return fraction and transverse separation functions, with their initial values, eventual interior bounds, exact crossing equation, normal-height identity and uniqueness over all real fractions. Consequently the existing signed-height derivative and sign-change lemmas apply to the actual selected fraction without an unproved differentiability premise. The additional normal-bump construction and comparison with the two physical resolutions are still separate work.

### Radial ambient motion and retained-piece clearance

`RadialMotion` constructs actual ambient isotopies between radial graphs avoiding a pole. The center is fixed and joint continuity at the center is proved even without a limiting radial direction. Boundary agreement gives shell or punctured-ball motions fixing the boundary and exterior, and the fixed-pole version fixes the entire return ray. Applications must still provide the relevant radial profiles and their boundary agreements.

`ConeClearance` correctly handles point-dependent contraction scales that approach zero. Positive scales use the uniform original-arc theorem; the zero locus must already miss the late cone. Earlier replacement chords remain a separate fixed set with their own clearance premise. The corner adapter explicitly assumes an actual homeomorphism realizing the contraction and fixing the chords and corner. It does not claim to construct that homeomorphism.

The module additionally constructs a radial separating homeomorphism for strictly separated compact retained/fixed early pieces and the original late arc. The complete crossing loops, which share the crossing point and include corner pieces, are not the sets separated by this endpoint. That distinction is necessary when assessing progress on the manuscript's cone-comparison lemma.

## Remaining assembly

The following obligations remain in the new fixed-return route. This is a statement about the connections established by these additions, not a claim that no related theorem exists elsewhere in the project.

1. Select the fixed return and anchored-good cutting planes in the required private windows, connecting the available analytic/genericity results to the manuscript's fixed-pencil quantifiers.
2. Freeze a nearby original embedded shortcut whose status differs from the edited shortcut, and construct the full ordered finite replacement family with the needed uniform private-window and retained-trace bounds.
3. Connect supported/unsupported window selection and the existing chord-order results to actual clearance of every earlier replacement chord from the relevant late cone and corner.
4. Use the analytic crossing coordinates to build the protected normal bump, identify nearby complete curves with the two local physical resolutions, and infer a status-changing event from the full family's endpoint statuses.
5. Construct the protected contraction of the edited early path, arrange the corner and zero-locus conditions, and extend the retained-piece separator to the complete crossing-loop comparison. Then apply the explicit radial motion to the actual resolution profiles.
6. Assemble those results into a new theorem with only the original analytic-knot and nontriviality hypotheses.

The accepted local theorems and their exact hypotheses are logged in full. No mathematical source was changed by this independent audit to obtain a pass.
