# Sources of the ergodic theory modules

The two imported results are the ergodic decomposition of invariant probability measures
and Kingman's subadditive ergodic theorem. All 21 Lean files are unchanged upstream
source files. They form the transitive import closure of
`PaperLib.Probability.Ergodic.ErgodicDecomposition` and
`PaperLib.Probability.Ergodic.KingmanSubadditive` outside Mathlib.

| Directory | Upstream commit | License |
|---|---|---|
| PaperLib | [Google DeepMind formal-papers, v4.36.0](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib) | [Apache 2.0](PaperLib/LICENSE), copyright 2026 Google LLC |
| TauCeti | [Tau Ceti, v4.36.0](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti) | [Apache 2.0](TauCeti/LICENSE), copyright 2026 The Tau Ceti contributors |

Both upstream releases use Lean v4.36.0 and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. File paths below each upstream project
root are preserved, except each root license is placed under its module directory.
The check `sha256sum -c SHA256SUMS` from this directory verifies the exact source files
and licenses. The local application of the two results is in
[`OneSided/PaperLib.lean`](../OneSided/PaperLib.lean).
