# Gromov's theorem on Lean 4.36

The Lake dependency [Aaron Hill's Gromov project](https://github.com/Aaron1011/gromov/tree/8db79f13cf211b570e3116301d91379fbc01cf3e)
is pinned to `8db79f13cf211b570e3116301d91379fbc01cf3e`. Its original toolchain
is Lean 4.33.0-rc2. The root project uses Lean 4.36.0 and a single Mathlib
revision for all the proofs. Apply the compatibility edits **after** restoring
the Lake dependencies, before the first build.

```sh
lake exe cache get
python3 compat/prepare_gromov.py
python3 compat/prepare_gromov.py --check
lake build
```

Use a fresh local checkout if the original package was edited independently.
The Python script verifies both input and output SHA-256 hashes. It checks
every input before writing. An already prepared file is left alone. The
manifest contains the upstream file path, hashes and zero-based, half-open
line replacements. It covers the transitive Gromov imports of
`Gromov.FormalConjecturesCheck` and the dependency's Lake configuration.
Other upstream entry points are outside this build. The edits are confined
to the local package in `.lake/packages/gromov`. Reapply them if that
directory is replaced. A dirty-dependency warning from Lake is expected.

## Proof boundary

[OneSided/GromovGrowth.lean](../OneSided/GromovGrowth.lean) calls
`FormalConjecturesCheck.gromov_forward`. This theorem is proved in the
pinned source from `GeneratesNS.main_gromov_theorem`. The interface uses
definitions corresponding to Google DeepMind's
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures).
The classification does not need the converse implication.
[OpenAI Math](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/PolycyclicRecognition/GromovImport.lean)
also invokes this theorem. The word-ball comparison in this project uses
the specific symmetric balls of the deck group estimate.

For a finite generating set S, adding the identity and inverses before
forming the n-th set power gives exactly the words of length at most n.
For n ≥ 1 we bound C(1+n)^d by (C·2^d)n^d. This preserves the degree and
supplies the numerical hypothesis required by the imported theorem.

## Porting notes

* Adapt the group generation, set membership, finite sum, matrix, central
  quotient and norm APIs. Update the analytic estimates for Mathlib's new
  definition of `MemLp` and the measurability condition in `eLpNorm`.
* Retain the noncommutative convolution estimates. The adapted Young
  inequality uses material from the
  [Carleson project](https://github.com/fpvandoorn/carleson/tree/1e6035263958c4f205ad23aec2de548c7fa01f64/Carleson/ToMathlib)
  in `MeasureTheory/Integral/MeanInequalities.lean`,
  `MeasureTheory/Function/LpSeminorm/CompareExp.lean` and
  `Analysis/Convolution.lean`. The local replacement and wrappers reside
  in the dependency's Carleson mean-inequalities file. The Haar-measure
  adapter is updated as well. See [Carleson.LICENSE](Carleson.LICENSE).
* Make the independent polynomial-growth and unitary arguments importable
  without rebuilding the harmonic-function arguments. Some long proofs are
  replaced by shorter arguments with the same conclusion.

The archive carries the pin and the edits. It does not contain a full
checkout of the Gromov project or precompiled proofs. Its upstream source
and the pinned Mathlib cache are needed to build from scratch.
