# Origin of the modules

The library `LRSpectrumFull` of this repository has 38 modules.  They are of three kinds.

## 1. Copied byte for byte from the public archive repository

`https://github.com/ElVec1o/lonely-runner-np-complete`, tag `v1.4.3`, directory `lean/LRSpectrumFull/` (version DOI 10.5281/zenodo.25602685).
Apache-2.0 as in the archive.  The file `VENDORED.sha256` lists the hashes in `sha256sum` format; the workflow checks them.

| Module | Lines | SHA-256 |
|---|---|---|
| `LRSpectrumFull/LonelyNP.lean` | 2149 | `7d975d6f8caa64f2ea8eaef06b784d813744c89a1d3b8317345459a943d355c3` |
| `LRSpectrumFull/LonelyNPWindow.lean` | 306 | `4212bb24e62d68d516fec5cca080090cadccbc95ff99a5f98c8fda1067d89703` |

## 2. Copied from the development tree (not in any public repository)

These files are the compiled versions of the author's development tree, with comment-only edits (internal file names and
instructions removed; the code lines are identical, checked by comparing the sources with comments stripped).
`MaxLoneliness` and `NearestInteger` also exist in the public repository `seven-speeds-lean`, with the same code lines and shorter
comments.  `Sext6.Gen5.*` and `Sext6.Gap.*` are not in any public repository.

| Module | Lines |
|---|---|
| `LRSpectrumFull/NearestInteger.lean` | 123 |
| `LRSpectrumFull/MaxLoneliness.lean` | 95 |
| `LRSpectrumFull/Sext6/Gen5/Check.lean` | 560 |
| `LRSpectrumFull/Sext6/Gen5/Lemmas.lean` | 112 |
| `LRSpectrumFull/Sext6/Gen5/Rplus.lean` | 76 |
| `LRSpectrumFull/Sext6/Gen5/Flag.lean` | 153 |
| `LRSpectrumFull/Sext6/Gen5/Gram.lean` | 72 |
| `LRSpectrumFull/Sext6/Gen5/Link.lean` | 237 |
| `LRSpectrumFull/Sext6/Gen5/Sound.lean` | 622 |
| `LRSpectrumFull/Sext6/Gen5/Rep5.lean` | 523 |
| `LRSpectrumFull/Sext6/Gen5/Alive.lean` | 331 |
| `LRSpectrumFull/Sext6/Gen5/Plane.lean` | 94 |
| `LRSpectrumFull/Sext6/Gen5/Sym.lean` | 161 |
| `LRSpectrumFull/Sext6/Gen5/CritExc.lean` | 256 |
| `LRSpectrumFull/RandomRunners/Count5Spec.lean` | 139 |
| `LRSpectrumFull/Sext6/Gap/Defs.lean` | 90 |
| `LRSpectrumFull/Sext6/Gap/Bridge.lean` | 82 |
| `LRSpectrumFull/Sext6/Gap/LowerA.lean` | 140 |
| `LRSpectrumFull/Sext6/Gap/LowerB.lean` | 75 |
| `LRSpectrumFull/Sext6/Gap/UpperCore.lean` | 175 |
| `LRSpectrumFull/Sext6/Gap/UpperTrap.lean` | 53 |
| `LRSpectrumFull/Sext6/Gap/Value.lean` | 119 |
| `LRSpectrumFull/Sext6/Gap/Cor.lean` | 183 |

## 3. The modules of the set `SpectrumLaws`

13 modules in `LRSpectrumFull/SpectrumLaws/` (1805 lines), same treatment as kind 2.

Names stay as in the development tree (module path `LRSpectrumFull....`) because `lake` resolves imports through the library name.
