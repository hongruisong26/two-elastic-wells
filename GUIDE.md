# Reading the formalization

The [archived preprint](https://doi.org/10.5281/zenodo.25844127) and this repository share the same mathematical source files. The links below identify the formal statements to compare with the paper.

## Entry points

| Manuscript | Lean statement |
|---|---|
| Theorem 1, including both hull formulations | [Elastic.Verified.full](Lean/ElasticFull.lean) |
| Lemmas 2 and 3, for Lipschitz maps on the open ball | [Elastic.QSingle.ball_rotation and ball_displacement](Lean/ElasticQSinglePaper.lean) |
| Lemma 4 and Proposition 5, on translated and rescaled balls | [Elastic.Verified.lem4_prop5](Lean/ElasticVerified.lean) |
| Rank-one connection and a common generating sequence | [Elastic.Sobolev.laminate_all_p](Lean/ElasticSobolevMain.lean) |
| Eight atoms and strict hull separation | [Elastic.Example.counterexample](Lean/ElasticExample.lean) and [Elastic.Verified.strict_example](Lean/ElasticFull.lean) |
| Smooth map with a nonzero mean minor | [Elastic.Covariance.smooth_example](Lean/ElasticCovExample.lean) |
| The thin layer at p = 1 | [Elastic.Endpoint.thin_layer](Lean/ElasticThin.lean), [mass](Lean/ElasticLayerMass.lean) and [thin_layer_tests](Lean/ElasticQThin.lean) |
| Appendix A | [Elastic.QC.cell_qc](Lean/ElasticQEnvelope.lean) and [Elastic.QC.two_wells_hull](Lean/ElasticFull.lean) |

The main result assumes distinct real symmetric positive definite matrices of order at least two and an exponent in the extended range from one to infinity. Uniform integrability of the generating gradients is required at one. Generation is local on relatively compact balls. The same constant matrix works almost everywhere on each connected domain. The relative matrix is the product of the second stretch and the inverse of the first. Indices of the decreasing singular values start at zero in Lean.

The direct proof uses the Piola identity, two radial tests and a weighted comparison of squared chord lengths. The alternative route through a hypothesis named FJM is absent from the dependency closure of the main theorem. The function-based hull is the intersection of the zero sublevel sets of continuous quasiconvex functions nonpositive on the wells. The tests are smooth compactly supported perturbations on the open unit ball. The cell integrand in Lean uses operator distance. Replacing it by Frobenius distance gives the same zero set by norm equivalence. The separate barycentric result requires no general theorem characterizing quasiconvex hulls.

## What the checks establish

The 195 Lean files comprise 191 proof modules, two mathlib adapters, an [audit module](Lean/ElasticAudit.lean) and a [replay program](Lean/Replay.lean). The audit traverses project dependencies of `Elastic.Verified.full` and checks for specific required and excluded declarations. The script checks the names and permitted axioms of all 786 reports. The replay program reads the compiled proof modules and checks that all collected declarations are eligible for replay. It then runs Lean's kernel replay and looks up seven named targets.

The two adapters and external libraries are imported into the replay environment. The checks concern the Lean statements. Comparing those statements to the prose, assessing originality and checking attribution require separate work.

## Build details

The [toolchain](Lean/lean-toolchain) selects Lean 4.36.0 and the [Lake manifest](Lean/lake-manifest.json) pins mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its transitive dependencies. The [verification script](scripts/verify.py) runs the following steps in `Lean/` after fetching dependencies.

```sh
lake build ElasticAudit
lake env lean -DwarningAsError=true ElasticAudit.lean
lake env lean -DwarningAsError=true --run Replay.lean
```

Running the commands manually prints the axiom reports. Use the Python script to enforce the allowlist and check that every expected report is present. Lake may issue module-system migration warnings when the archived sources import mathlib. Keep the original files unchanged when reproducing v1.

## Archive correspondence

In the [Zenodo record](https://zenodo.org/records/25844127), open `E6-arXiv.zip`. The 200 files in `anc/Lean/` appear here under `Lean/`. The only added file in that directory is the Lake manifest. The SHA-256 list is the subset of `anc/SHA256SUMS.txt` covering those 200 files. From the repository root on Linux, run `sha256sum --check --quiet zenodo-v1.sha256`. For independent verification compare the list with the archived original.

The archive's `anc/README.md` and `anc/verification.txt` document the earlier Windows offline build. That route uses [verify.py](Lean/verify.py), [library.py](Lean/library.py) and a prepopulated external toolchain. It substitutes locally compiled, hash-checked mathlib sources for missing cache entries. The Lake build instead uses the two direct imports in [ElasticAE](Lean/ElasticAE.lean) and [ElasticRankDensity](Lean/ElasticRankDensity.lean). The two verification routes can yield different internal declaration counts.
