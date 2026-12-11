# Continuous Hopf triangles — full Lean 4.36 formalization

The unrestricted continuous Hopf-triangle existence theorem is proved in this source. The final declarations are:

- `Trefoil.Hopf.continuous_hopf_triangles`
- `Trefoil.Hopf.continuous_hopf_six_points`
- `Trefoil.Hopf.continuous_embeddings_hopf`

## Exact mathematical statement

Let A and B be two disjoint continuous embedded circles in three-dimensional Euclidean space. Suppose no embedded sphere separates their images. Then there are three distinct points on A and three distinct points on B such that the two inscribed, nondegenerate triangle boundaries form an ambient Hopf link.

The conclusion is an ambient isotopy to the fixed union

- `{(cos t, sin t, 0) : t ∈ ℝ}`;
- `{(1 + cos t, 0, sin t) : t ∈ ℝ}`.

No analyticity, differentiability, regularity, tameness, finite-type invariant, geometric extraction oracle, or preselected simplex is assumed. The theorem includes continuous embedded circles which may be wild.

## Input and output definitions

`SourceCircle` is `AddCircle (1 : ℝ)`. `Space` is `EuclideanSpace ℝ (Fin 3)`.

`ContinuousRing` contains only a map from `SourceCircle` to `Space` and a proof that it is a topological embedding. Its carrier is the actual range of that map.

`EmbeddedSphereSeparates S T` requires a topological embedding of a positive-radius round sphere into space and two disjoint open sets partitioning its complement, with S and T on opposite sides. The final hypothesis excludes such a separator.

`InscribedHopfTriangles S T` asserts the existence of two triples of spatial points, with each triple belonging to its respective original carrier, affine independence of each triple, and an ambient isotopy of the union of their actual convex-hull intrinsic frontiers to `standardHopf`. For a nondegenerate triangle, this intrinsic frontier is its triangle boundary.

The expanded theorem `continuous_hopf_six_points` returns the source-circle parameters themselves. It proves that each parameter triple is injective, that every red spatial vertex differs from every blue spatial vertex, that both spatial triples are affinely independent, and that their actual triangle-boundary union has the stated ambient isotopy.

`continuous_embeddings_hopf` exposes the same conclusion directly for two functions `f g : SourceCircle → Space` with embedding, disjoint-range, and nonsplitting hypotheses.

`AmbientIsotopic` means one family of ambient homeomorphisms indexed by the closed unit interval, starting at the identity, with jointly continuous forward and inverse maps and the required endpoint image. It is not a combinatorial substitute for Hopf linking.

## Proof construction

1. The radial-intersection theorem supplies mutual hull-interior anchors on the two original rings.
2. The anchored-simplex construction selects actual source vertices and a positive finite support. Non-anchor support points avoid the line through the mutual anchors.
3. General mutual-piercing triangle recognition supplies the ambient Hopf isotopy using two radial motions and an affine frame.
4. The complete straddled-crossing theorem handles both original-source endpoint perturbation and planar source neighborhoods, including the reverse-pair limit construction.
5. If both source rings are spatial, the blue anchored simplex is a triangle or tetrahedron. The triangle case uses the finite-section algorithm and resolves both its strict-section and boundary-crossing outcomes. The tetrahedron case chooses the first face exit by a positive-coordinate pivot, handles an edge exit, and resolves all inside, outside, and boundary positions of the second section point.
6. If either ring is planar, a source chord on the other ring is chosen with a plane intersection different from the retained anchor. Anchor-preserving boundary avoidance and the finite-section algorithm then produce the required triangles. Both signs and all vertices are derived from the original sources.
7. The spatial/planar dimension split assembles the unrestricted theorem. The final expanded theorem selects three original source parameters on each component and verifies their distinctness.

All global cases are implemented. No geometric case remains as an extra hypothesis of the final theorem.

## What changed from checkpoint 05

This release adds 43 public theorem roots and completes the spatial triangle, spatial tetrahedron, and global planar-ring cases. The combined source has 5,668 lines and 244 public theorem roots. All 102 inherited baseline modules retain their recorded hashes.

The development checkpoint filenames and earlier verification records retained in the archive are historical. The final declarations listed above and the newest verification record describe this completed release.

## Verification result

The December 9 final build and recursive dependency audit passed. All 244 public theorem roots passed, including all three final existence theorems. Each final theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. No Lean source changed during verification, and all 102 baseline-module hashes are unchanged.

## Verification and trust boundary

`verify.py` rebuilds the combined source and runs `Audit.lean`. The recursive dependency audit permits only:

- `propext`
- `Classical.choice`
- `Quot.sound`

It rejects every other axiom, including unfinished-proof axioms, and rejects any dependency in the `Trefoil.Intrexagon` namespace. The final theorem statements, relevant definitions, and their axioms are printed in the audit log. Source hashes are checked before and after verification.

The combined source contains no `sorry`, `admit`, custom axiom, or opaque declaration. `BASELINE_SOURCE_SHA256.json` records the unchanged baseline modules. `AUDIT_ROOTS.json` lists every audited public theorem root. The newest `verification-runs/*/result.json` records the compiler version, build and audit exit codes, timestamps, hashes, and source-stability check.

This is a Lean formalization and recursive dependency audit, not an independent reimplementation in a second proof assistant.

## Reproduction

Pins:

- Lean `leanprover/lean4:v4.36.0`, compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

After obtaining the pinned dependencies and their cache:

```sh
lake exe cache get
python3 verify.py
```

Or provide the pinned executable:

```sh
python3 verify.py --lake /absolute/path/to/lean-4.36.0-linux/bin/lake
```

The archive includes the combined source, required baseline modules, pins, manuscript, and verification evidence. Downloaded dependencies and compiled files are omitted. The separate `.lean` download is identical to `HopfOneSimplexExtraction.lean` and requires the archive's baseline modules plus the pinned Mathlib.
