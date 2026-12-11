# Lean 4.36 environment recovery

The exact project compiler and dependencies are usable. Fresh core and Mathlib positive controls passed, and deliberately false controls were rejected for the expected type errors. This environment task did not compile a project theorem.

## Recovered versions

- Official Lean 4.36.0 Linux x86-64 distribution, compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- Official archive size: 607,649,028 bytes.
- Official release API SHA256, matched after download: `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`.
- Safe extraction checked 18,901 archive members and 3,216,410,722 declared uncompressed bytes, including persisted regular-file contents.
- Mathlib source: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- All nine package sources match the project manifest and have clean Git status after provisioning.
- The upstream cache command retrieved and decompressed 3,773 matching dependency artifacts for 127 direct external import roots in the project. The cache command exited zero. These are reused compiled dependencies, not a complete from-source Mathlib rebuild.

The project toolchain, manifest and Lake configuration were not changed by recovery. No compiler launcher workaround or toolchain downgrade was used.

## Local use

`runtime_env.json` records absolute paths and Lake's resolved import paths. The stock binaries are under `runtime/lean-4.36.0-linux/bin` relative to this directory.

From the project directory, invoke the recovered `lake` with that runtime's `bin` directory prepended to the child process's `PATH`. Clear any stale inherited `LEAN_PATH`, `LEAN_SRC_PATH`, `LEAN_SYSROOT`, and `LAKE_HOME` before doing so. Ordinary commands are:

```text
lake build +ModuleName:olean
lake env lean Path/To/File.lean
```

Build imported project modules first. `lake env lean` alone does not rebuild their dependencies. New project modules may need to be registered in the package's module list before using a Lake target. Preserve the project's configured Lean options when compiling source manually.

## Evidence

- `release_probe.json` and `compiler_asset.json`: official release and selected asset metadata.
- `compiler_download_receipt.json`: size, checksum and source URL.
- `source_provision_receipt.json`: each checkout, required and observed commit, and status.
- `CoreGood.lean.log`, `CoreBad.lean.log`, `core_controls.json`: core controls.
- `MathlibGood.lean.log`, `MathlibBad.lean.log`, `mathlib_controls.json`: Mathlib controls.
- `cache_roots.json`, `cache_command.json`, `cache_get.log`, `cache_result.json`: exact cache scope and result.
- `recovery_verdict.json`: consolidated version, source, control and limitation record.

The Mathlib control imports analytic isolated zeros, real additive circles and the ring tactic. Its accepted endpoint has only `propext`, `Classical.choice`, and `Quot.sound`. The negative control asserts `0 = 1` and fails by type mismatch; rejection was not caused by a missing import.

## Reproduction and scope

The provisioning scripts retain the exact source-pinned procedure and have safeguards against overwriting an existing compiler archive or package checkout. They are recovery tools, not a proof verifier. On another machine, recover a fresh environment, then run the project's relevant proof targets and endpoint audits.

The compiler archive was authenticated against metadata obtained from the official GitHub release API. Package source identities were checked through Git. Compiled Mathlib artifacts came from the official community cache; this task did not independently reconstruct those artifacts from source or attest every compiled dependency.

For a compact source-and-evidence delivery, include this report, scripts, JSON files, controls and logs. The bulk `runtime/`, `mathlib_cache/`, and downloaded compiler archive can be delivered separately when desired.
