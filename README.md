# One-sided periodic data and Anosov transitivity

[中文说明](README.zh.md) · [Sources and reuse](SOURCES.md) · [Proof audit](Audit.lean) · [GitHub Actions](https://github.com/jiesongzhang/lean4-anosov-transitivity/actions/workflows/lean.yml)

A **conditional Lean 4 formalization** of the mixing and transitivity argument in Sections 2–6 of *One-sided periodic data and the classification of Anosov diffeomorphisms*. The smooth Anosov realization is still open. This project does not address topological classification.

## Main theorem

Let $f$ be a homeomorphism of a compact connected metric space. Let $C$ be an invertible real linear cocycle with continuous finite-time distortion functions. The intended cocycle is the stable derivative in isometric frames. The geometric data require fiber dimension at least two.

[**`transitive_of_detection`**](OneSided/Detection.lean) and **`mixing_of_detection`** prove the two conclusions under the following hypotheses.

1. At each periodic point the least-period return admits a complexification with just one spectral modulus. Different periodic orbits can have different moduli. Jordan blocks are allowed.
2. If an ergodic probability has a strictly positive asymptotic log-distortion rate, **some** positive-period orbit has a strictly positive asymptotic return rate. No accuracy or common rate is required.
3. [`GeometricInputs`](OneSided/Main.lean) supplies spectral and leaf geometry for a positive iterate. The outstanding constructions are listed below.

Here the finite product $A_n(x)$ has distortion $K(A_n)=\lVert A_n\rVert\lVert A_n^{-1}\rVert$. The return rate at $f^kp=p$ uses $\lim_m \log K(A_{km}(p))/(km)$, which can vanish even when $K(A_k(p))$ is large. The conclusion of mixing gives a hit from any nonempty open set to any other at **every sufficiently large time** for the original map.

```lean
import OneSided
open OneSided

#check transitive_of_detection
#check mixing_of_detection
#check transitive_of_periodic_approximation
#check transitive_of_coneBlocks
#print axioms transitive_of_detection
```

## Where each argument lives

| Step | Proven result |
|---|---|
| [Least periods](OneSided/LeastPeriod.lean) and [return powers](OneSided/Gelfand.lean) | The Gelfand formula for a return and its inverse gives zero periodic gap from equal moduli. |
| [Ergodic components](OneSided/PaperLib.lean) and [uniformity](OneSided/Periodic.lean) | Kingman's invariant limit agrees almost everywhere with the rate of a typical ergodic component. Positive-gap detection, empirical-measure compactness and subadditive blocking then give a uniformly subexponential envelope. |
| [Brackets](OneSided/Bracket.lean), [plaques](OneSided/Plaques.lean) and [volume](OneSided/Volume.lean) | Fixed-scale brackets with contractions and locally bounded lifts give arbitrarily small intrinsic intersections. The inverse basin has a first boundary point. The backward volume argument rules out a fixed ball in sufficiently small transported patches. |
| [Energy](OneSided/Energy.lean) and [boundary estimates](OneSided/Boundary.lean) | Critical energy estimates and a dyadic covering argument give a uniform diameter estimate from the cutoff, doubling and local Poincaré inputs. |
| [Radial paths](OneSided/Radial.lean), [lifts](OneSided/Lifting.lean), [patches](OneSided/Patch.lean) and [disk geometry](OneSided/Geometry.lean) | The distance to the basin complement, local speed bounds and the chain rule give the segment estimates. The terminal box is applied to a connected arc. |
| [Continuation](OneSided/Continuation.lean) and [exclusion](OneSided/Exclusion.lean) | A single pullback time works for every radius below the first boundary radius. Finite continuation and continuity at the boundary exclude a proper repeller. |
| [Spectral argument](OneSided/Spectral.lean) | The cyclic source data and connectedness yield mixing. The conclusion descends from the chosen positive iterate to the original map. |

### Two routes to periodic detection

* [Periodic approximation](OneSided/PaperLib.lean) gives a periodic return rate arbitrarily close to a given ergodic rate. This stronger input is sufficient. A proof for the derivative of a smooth Anosov map is still needed.
* [Exponential closing](OneSided/Closing.lean) follows from cyclic shadowing and contracting orbit cores. [Recurrence](OneSided/RegularReturns.lean) and the [cone test](OneSided/Cone.lean) yield a positive periodic gap from a positive-measure block with robust finite-time estimates for conjugation on endomorphisms. Constructing these blocks remains a hypothesis.

### Remaining smooth inputs

* Construct the stable derivative cocycle, the complexification at each return and a periodic detection argument. The abstract scalar continuity assumption alone gives no such detection result.
* Supply a trapping neighborhood and the cyclic structure of a source basic set. The [spectral input](OneSided/Spectral.lean) includes relative mixing of the return on one cyclic piece.
* Construct proper intrinsic leaves with minimizing segments, contracting orbit brackets, volume data and local holonomy boxes. [ChangeOfVariables](OneSided/ChangeOfVariables.lean) supplies a separate constructor for the branch estimate under smooth coordinate and density hypotheses.
* Realize the local Jacobian samples, cutoff transport and weak Poincaré inequality. Construct admissible prefixes and prove the extension, displacement continuity, track and local disk hypotheses in [Transport](OneSided/Continuation.lean). The segment estimate is a theorem derived from these data.

## Build and verify

Use elan with the checked-in Lean 4.36.0 toolchain and Lake manifest.

```sh
(cd Vendor && sha256sum -c SHA256SUMS)
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env bash replay.sh --vendor
```

[Audit.lean](Audit.lean) typechecks the open-set conclusion and checks every declaration from the project modules and the shared Jacobian module for unsafe declarations and unexpected axioms. It also traces selected steps of the two proof routes. The replay script runs Lean's kernel checker separately on each project module and the shared Jacobian module. The optional `--vendor` flag adds the imported PaperLib and TauCeti sources. See [verification.txt](verification.txt) for the local run.

## Dependencies and license

[Lean 4 Mathlib](https://github.com/leanprover-community/mathlib4) and [lean4-smooth-dynamics](https://github.com/jiesongzhang/lean4-smooth-dynamics) are pinned by Lake. [Vendor](Vendor/README.md) preserves the upstream code, revisions, checksums and licenses of the ergodic theory imports. Repository code is available under [Apache-2.0](LICENSE). Development and verification used OpenAI Codex.
