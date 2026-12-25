# Lean sources

Lean `leanprover/lean4:v4.30.0`, Mathlib `v4.30.0` (pinned in `lake-manifest.json`).  `38` modules, 8731 lines.
Root module `LRSpectrumFull.lean` imports `LRSpectrumFull.SpectrumLaws.Audit`, which imports every module of the set.
Build one target at a time (as `scripts/ci/build.sh` does): `lake build LRSpectrumFull.<Module>`; never a bare `lake build` on a small machine.
See `VENDORED.md` for where each module comes from.

This directory is part of the catalogue repository (version 0.2.0); the Rust crate and the tables are outside it and are not imported by any Lean file. The Lean check of this repository is pending (see the top of the top-level `README.md`). Comments in the Lean files that mention "internal report" refer to unpublished notes of the author that are not shipped.
