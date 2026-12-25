/-!
Root module of the Lean project of this repository.  It imports the audit module of `LRSpectrumFull/SpectrumLaws/`, which imports
all modules of the set; the continuous-integration workflow builds the 38 modules one by one instead (`scripts/ci/build.sh`).
-/
import LRSpectrumFull.SpectrumLaws.Audit
