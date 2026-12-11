# Independent source inventory review

The current mathematical contribution contains **52 modules, 11,992 source lines, 387 explicit public theorem declarations, and 35 explicit private theorem declarations**. All **1,021** Lean files in the original Lean 4.36 NewApproach baseline remain byte-identical. The complete per-file hashes, declaration names, counts, and comparisons are in [final-source-comparison.json](final-source-comparison.json).

## Scope and counting

The inventory covers all 50 files in `Intrexagon/FixedReturn/` and the two recognition ports, [ThreePiercingChamber.lean](../Trexagon/ThreePiercingChamber.lean) and [ThreePiercingTransverse.lean](../Trexagon/ThreePiercingTransverse.lean). It excludes the aggregate import file and verification/control modules from mathematical counts. Source lines include comments and blank lines. Theorem counts include explicit `theorem` and `lemma` declarations; generated Lean constants are excluded. Nested comments and string literals are removed before declaration scanning. The same counter reproduces the prior inventory's 33 modules, 7,870 lines, 259 public and 23 private theorem declarations.

There are also **51 public and 1 private explicit definitions** (`def`, `abbrev`, or `opaque`). Structures and generated declarations are recorded separately where present in the JSON.

## Comparison with the original baseline

All 1,021 original `.lean` paths are present, and each current file is byte-identical to its counterpart in `Intrexagon_Lean436_NewApproach/Trexagon`. There are no modified or missing baseline Lean files. The comparison uses direct byte equality and records SHA256 for each file. The reference archive hash is `7f03f6747970f9e921116a6b171437fe498884a5fce440ab095f74540392ea5c`.

## Comparison with the delivered round-2 package

The comparison uses the actual expanded `Intrexagon_FixedReturn_Lean436_Continuation/Trexagon` package. Its 33 mathematical module hashes match its recorded final inventory. **30 of those 33 mathematical modules remain byte-identical.** The only changed older mathematical modules are:

| File | Prior lines | Current lines | Inserted | Removed | Added public theorem |
|---|---:|---:|---:|---:|---|
| [OriginalResolution.lean](../Trexagon/Intrexagon/FixedReturn/OriginalResolution.lean) | 380 | 512 | 132 | 0 | `actual_crossing_uniform_resolutions` |
| [SelectedResolutions.lean](../Trexagon/Intrexagon/FixedReturn/SelectedResolutions.lean) | 116 | 223 | 107 | 0 | `exists_selected_uniform_opposite_resolutions` |
| [StageResolution.lean](../Trexagon/Intrexagon/FixedReturn/StageResolution.lean) | 105 | 185 | 80 | 0 | `actual_stage_uniform_resolutions` |

These three changes insert **319 lines** and three stronger uniform-resolution theorems. The line-by-line comparison removes or replaces no old source lines: the original statements and proofs remain in order.

The round-3 work adds **19 mathematical modules**, totaling **3,803 lines, 125 public and 12 private theorem declarations**:

`ClearingTransport`, `Conclusion`, `EndpointPerturbation`, `FinitePrivateMotion`, `LocalComparison`, `OrderedSubfamily`, `PreparationCones`, `PreparationGeometry`, `PreparationOrdered`, `PreparationPlanes`, `PreparationReturn`, `PreparationScale`, `PreparationStatus`, `PreparedEndpointPerturbation`, `PreparedFamily`, `PrunedComparison`, `ResolutionProfile`, `StageComparison`, `SupportedPruning`.

Together, the new modules and insertions add 4,122 lines, 128 public and 12 private theorem declarations relative to round 2. No earlier mathematical module is missing. Outside the mathematical inventory, the aggregate import module and the positive-control/audit modules also differ from the prior package; these ongoing verification changes are identified in the JSON and are not treated as mathematical-source changes.

## Protected definitions and dependency pins

The public statement file, ambient-isotopy definitions, toolchain file, and dependency manifest all match the original baseline, the prior package, and the expected hashes:

| File | SHA256 |
|---|---|
| [Trefoil/Statement.lean](../Trexagon/Trefoil/Statement.lean) | `2eb334de7e177eabeaca722a89af89b5a73e9ca8b85a50badb635bdaf85a47d4` |
| [Trefoil/Ambient.lean](../Trexagon/Trefoil/Ambient.lean) | `71dc2296fd987845b96164a64565ae809d086bc9be4d90b406cc1c96b649a707` |
| [lean-toolchain](../Trexagon/lean-toolchain) | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| [lake-manifest.json](../Trexagon/lake-manifest.json) | `622326109330783edff4371605ca03b2b6f772c82964ac6eac699357c2829a49` |

The toolchain remains `leanprover/lean4:v4.36.0`. Both the Mathlib revision and input revision remain `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Evidence boundary

The mathematical files remained unchanged during this inventory pass. This report establishes source counts and historical byte comparisons. It does **not** assert that the aggregate, audit, control, or package-configuration files have reached their final snapshot. The final combined verifier must separately establish complete source-snapshot stability, checked proof dependencies, forbidden-endpoint exclusions, and the positive/negative controls.
