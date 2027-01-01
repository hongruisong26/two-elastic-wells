# Incompatibility of Two Elastic Wells in Arbitrary Dimension

[![Verify Lean proofs](https://github.com/hongruisong26/two-elastic-wells/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/hongruisong26/two-elastic-wells/actions/workflows/verify.yml)

**Hongrui Song** · Lean 4.36.0 · [Preprint and archived sources, v1](https://doi.org/10.5281/zenodo.25844127)

[Main theorem](Lean/ElasticFull.lean#L62-L72) · [Definitions](Lean/ElasticSobolevField.lean#L26-L39) · [Proof guide](GUIDE.md) · [Verify locally](#verify-locally)

For two distinct symmetric positive definite stretches $A$ and $B$ in dimension $n \ge 2$, when must a gradient Young measure supported on $SO(n)A \cup SO(n)B$ concentrate at a single matrix?

[**Theorem 1**](Lean/ElasticFull.lean#L62) identifies the exact condition. The two wells have no rank-one connection if and only if every such $L^p$ gradient Young measure on a connected open domain is almost everywhere the same Dirac mass. The range is $1 \le p \le \infty$, with uniform integrability of the generating gradients at $p=1$. The formalization uses local generation on interior balls.

## Where to start

| Question | Source |
| --- | --- |
| How is the rank condition expressed? | [Ranks of differences of rotated matrices](Lean/ElasticCriterion.lean#L30-L33) |
| Where does the endpoint assumption enter? | [Sobolev sequences](Lean/ElasticSobolevLp.lean#L66-L70) |
| What happens when there is a rank-one connection? | [A common generating sequence for all exponents](Lean/ElasticSobolevMain.lean#L31) |
| Which hulls are computed? | [Quasiconvex and barycentric hulls](Lean/ElasticFull.lean#L62-L72) |
| Which earlier conditional results are excluded? | [Dependency check for the main theorem](Lean/ElasticAudit.lean#L987) |

## Verify locally

Install [elan](https://github.com/leanprover/elan), Git and Python 3.10 or newer. From the repository root, run the following commands. On Windows, use `python` if needed.

```sh
python3 scripts/verify.py --fetch-only
python3 scripts/verify.py
```

The first command downloads the pinned dependencies and requests the mathlib cache for the imported modules. The second builds the project, checks the dependency scan and 786 axiom reports, and runs [kernel replay](Lean/Replay.lean). The audit permits only `propext`, `Classical.choice` and `Quot.sound`. Replay uses a fresh environment with the same Lean kernel and trusts the imported libraries.

[GitHub Actions](.github/workflows/verify.yml) also compares the 200 archived project files with [their v1 checksums](zenodo-v1.sha256). The [guide](GUIDE.md) explains the scope and the original offline verification route.

## Citation and permissions

Hongrui Song (2026). *Incompatibility of Two Elastic Wells in Arbitrary Dimension*. Preprint, v1. [doi:10.5281/zenodo.25844127](https://doi.org/10.5281/zenodo.25844127).

The manuscript is available on Zenodo. See [LICENSE](LICENSE) for permissions covering this repository.

**Use of generative AI.** ChatGPT and Codex were used extensively in proof development and checking, Lean formalization, and manuscript drafting and revision. Gemini assisted with editing and layout.
