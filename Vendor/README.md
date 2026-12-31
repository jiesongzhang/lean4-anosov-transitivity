# Pinned sources for topological dynamics and ergodic theory

The 24 unmodified Lean source files form the non-Mathlib import closures of

* `PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters` (three files),
* `PaperLib.Probability.Ergodic.ErgodicDecomposition` and
  `PaperLib.Probability.Ergodic.KingmanSubadditive` (21 files together).

The first group supplies canonical coordinates, expansivity, uniform plaque
contraction and the Bowen–Walters theorem. The second group is used in the
optional periodic route.

| Directory | Upstream commit | License |
|---|---|---|
| PaperLib | [Google DeepMind formal-papers, v4.36.0](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib) | [Apache 2.0](PaperLib/LICENSE), copyright 2026 Google LLC |
| TauCeti | [Tau Ceti, v4.36.0](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti) | [Apache 2.0](TauCeti/LICENSE), copyright 2026 The Tau Ceti contributors |

Both upstream releases use Lean v4.36.0 and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. File paths below each upstream project
root are preserved, except each root license is placed under its module directory.
The check `sha256sum -c SHA256SUMS` from this directory verifies the exact source files
and licenses. See the applications in
[Canonical](../OneSided/Canonical.lean), [FixedScale](../OneSided/FixedScale.lean),
[TopologicalSource](../OneSided/TopologicalSource.lean) and
[PaperLib](../OneSided/PaperLib.lean).

## Nilpotent groups

The five Lean files under `OAI/Probability/CriticalPercolation/Nilpotent`
are adapted from [OpenAI Math](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Probability/CriticalPercolation/Nilpotent).
They supply the finite generation of subgroups of finitely generated
nilpotent groups. See [OAI/NOTICE](OAI/NOTICE) for the source, changes
and [license](OAI/LICENSE). The coordinate construction, extension by
polynomial identities and the lattice argument are in the OneSided modules.

Gromov's polynomial growth theorem is a separate pinned Git dependency.
See [the compatibility notes](../compat/README.md).
