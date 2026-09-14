# Exact growth rate of reversible pebbling: Lean 4 proof artifact

Version 1.0.0. Tetsuo Yokoyama, Nanzan University.

Companion software for *The Exact Growth Rate of Space-Optimal Reversible
Pebbling on Chains*. This source-only artifact contains the Lean proofs and
their transitive project dependencies, without research notes or Git history.

## Reproduce

Install [elan](https://github.com/leanprover/elan), Python 3, Git, and the usual
Lean platform prerequisites. In this directory run:

```sh
lake exe cache get
python3 verify.py
```

The first command downloads the locked dependencies and optional precompiled
Mathlib cache. The verifier builds the project, checks file hashes and explicit
statements, and prints the axiom dependencies of the seven entry points below.
It exits unsuccessfully on a failed check and writes `verification-result.json`
on success. An initial run requires internet access, several GB of disk space,
and potentially tens of minutes for the computational certificates.
No research repository, private files, Rocq installation, or AI service is needed.

Lean is pinned to `leanprover/lean4:v4.31.0`; exact external dependency revisions
are recorded in `lake-manifest.json`. Do not run `lake update` for reproduction.
For a fresh project rebuild, unpack the ZIP into a new directory first.

## Theorem map

All declaration names below have prefix `RevPebbling.`.

| Paper result | Lean declaration |
| --- | --- |
| Exact growth constant, c = 2^(1 + κ*) | `Final.c_eq_two_rpow_kappaStar` |
| Attainment of the supremum defining κ* | `KappaAttainment.exists_max` |
| Certified enclosure of κ* | `KappaEnclosure.kappaStar_enclosure` |
| 2.517064836893816 ≤ c ≤ 2.517064836893817 | `KappaEnclosure.c_decimal_bracket` |
| Complete computation at minimum space: log T(n,Smin(n))/log n → log c/log 2 | `RateTransferLow.tendsto_log_gameT_Smin` |
| Complete cost expressed through the half-reach marginal stream | `HalfReachQuantile.gameT_Smin` |
| Half-reach lower bound from dispersion | `HalfReachDispersion.gameH_left_ge_of_dispersion` |

`BlockSim.c` is defined from the submultiplicative growth sequence, not assigned
the decimal value. `GameCompleteCost.gameT` and `RateTransfer.Smin` define the
game cost and minimum space. `Audit.lean` prints these definitions and the
entry-point types. The complete-rate proof uses a capacity argument; the
half-reach/dispersion modules additionally formalize the manuscript's route.

The audit permits only Lean's standard axioms `propext`, `Classical.choice`,
and `Quot.sound`. In particular, it rejects `sorryAx` and native-decision axioms
in these results' transitive proof dependencies. This is a check of the stated
formal results, not an automated check of correspondence with every sentence
of the manuscript. It does not assert that every auxiliary declaration in the
imported source has the same axiom dependencies.

## Provenance, attribution, and citation

`PROVENANCE.json` records the immutable source commit and original/exported
source hashes. Lean comments were removed to exclude obsolete development
notes; proof code was retained and blank lines normalized. `RevPebbling.lean`
is a dedicated import root. The upstream Lake package version is retained;
the archive's release version is 1.0.0. External packages are fetched separately
under their respective licenses. This project's license is MIT (see `LICENSE`).

The formalization was constructed from the manuscript using Anthropic's
then-latest AI agent. This work was supported by JST CREST, Grant Number
JPMJCR24I4, Japan.

The public source repository is [https://github.com/yokoyama-lab/reversible-pebbling-exact-rate](https://github.com/yokoyama-lab/reversible-pebbling-exact-rate). Cite the
[v1.0.0 release](https://github.com/yokoyama-lab/reversible-pebbling-exact-rate/releases/tag/v1.0.0) together with the companion
paper where appropriate. No DOI has been assigned. Bibliographic fields
are provided in `CITATION.cff`. The release asset is the original verified
source ZIP; this GitHub tree changes only publication documentation and
adds a build-product ignore file and the recorded verification result.
