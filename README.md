# One-sided subexponential distortion and Anosov transitivity

[中文说明](README.zh.md) · [Standalone test](CheckEq11.lean) · [Sources](SOURCES.md) · [Audit](Audit.lean) · [GitHub Actions](https://github.com/jiesongzhang/lean4-anosov-transitivity/actions/workflows/lean.yml)

This Lean 4 project proves a **conditional mixing theorem** from equation (1.1) of *One-sided periodic data and the classification of Anosov diffeomorphisms*. It formalizes the geometric argument in Sections 3–6. The construction of the geometric inputs for an arbitrary smooth Anosov system remains open. Topological classification is outside the scope of the project.

## Main theorem

Let $f$ be a homeomorphism of a compact connected metric space and let $A$ be an invertible real linear cocycle with continuous finite-time distortion functions. Write $A_n(x)$ for the product over the orbit segment starting at $x$. For the stable derivative, the hypothesis is

$$
K_s(n)=\sup_{x\in M}\bigl(\lVert A_n(x)\rVert\,\lVert A_n(x)^{-1}\rVert\bigr),
\qquad \lim_{n\to\infty}\frac{\log K_s(n)}{n}=0. \tag{1.1}
$$

Both norms use the same segment. The supremum is taken at exactly time $n$. No rate assumption is imposed on the other bundle.

[Subexponential.lean](OneSided/Subexponential.lean) proves **`mixing_of_eq11`** and **`transitive_of_eq11`** for $f$ from (1.1) and `GeometricInputs`. The latter specifies dimension at least two, a positive iterate $f^N$, [cyclic source data](OneSided/Spectral.lean) for this iterate and [leaf geometry](OneSided/GeometricCore.lean) with the distortion bound $D_j=\max_{0\le i\le Nj} K_s(i)$. The proof derives subexponential growth of $D_j$ directly, excludes proper repellers, then uses connectedness and the spectral input to recover mixing of $f$. The exclusion step `no_repeller_of_eq11` uses no spectral decomposition.

```lean
import OneSided.Subexponential
open OneSided

#check mixing_of_eq11
#check transitive_of_eq11
#check open_sets_of_eq11
#print axioms mixing_of_eq11
```

The [standalone test](CheckEq11.lean) expands (1.1) and the conclusion on open sets. It rejects imports of the periodic route, PaperLib and TauCeti. No periodic spectrum, periodic approximation, Lyapunov decomposition or shadowing hypothesis is required by this proof.

## Ways to verify and transport (1.1)

| Result | Lean declaration |
|---|---|
| The limit in (1.1) is equivalent to subexponential growth of the running maximum. | `Cocycle.equation11_iff` |
| For each $\varepsilon>0$ a single length $n>0$ with $\log K_s(n)<\varepsilon n$ suffices. The length is uniform in $x$. | `Cocycle.equation11_iff_good_lengths` |
| Testing along multiples of any fixed positive integer suffices. | `Cocycle.equation11_iff_multiples` |
| Uniform quasiconformality or a uniform polynomial bound implies (1.1). | `Cocycle.equation11_of_bounded`, `Cocycle.equation11_of_polynomial` |
| [Varying fibers](OneSided/Fibers.lean) admit the intrinsic formulation. Pointwise isometric frames preserve each distortion and need no regularity. | `mixing_of_intrinsic_eq11`, `FiberCocycle.framed_Ks`, `mixing_of_fiber_eq11` |
| A [change of frame](OneSided/MetricChange.lean) with uniformly bounded condition number preserves (1.1). Only the endpoint coordinate changes enter. | `Cocycle.FrameChange.equation11_iff_of_condition` |
| Applying the hypotheses to the inverse gives mixing in forward time. | `mixing_of_inverse_eq11` |

[Shear.lean](Shear.lean) gives a worked example on $\mathbb R^2$ with the max norm. The constant shear $(x,y)\mapsto(x,y+x)$ has distortion $(1+n)^2$ at time $n$. It satisfies (1.1) and has unbounded distortion. The example concerns a linear cocycle.

## Where each argument lives

| Step | Proven result |
|---|---|
| [Brackets](OneSided/Bracket.lean), [plaques](OneSided/Plaques.lean) and [volume](OneSided/Volume.lean) | Fixed-scale brackets with contractions and locally bounded lifts give arbitrarily small intrinsic intersections. The inverse basin has a first boundary point. The backward volume argument rules out a fixed ball in sufficiently small transported patches. |
| [Energy](OneSided/Energy.lean) and [boundary estimates](OneSided/Boundary.lean) | Critical energy estimates and a dyadic covering argument give a uniform diameter estimate from the cutoff, doubling and local Poincaré inputs. |
| [Radial paths](OneSided/Radial.lean), [lifts](OneSided/Lifting.lean), [patches](OneSided/Patch.lean) and [disk geometry](OneSided/Geometry.lean) | The distance to the basin complement, local speed bounds and the chain rule give the segment estimates. The terminal box is applied to a connected arc. |
| [Continuation](OneSided/Continuation.lean) and [exclusion](OneSided/Exclusion.lean) | A single pullback time works for every radius below the first boundary radius. Finite continuation and continuity at the boundary exclude a proper repeller. |
| [Spectral argument](OneSided/Spectral.lean) | The cyclic source data and connectedness yield mixing. The conclusion descends from the chosen positive iterate to the original map. |

## Optional route from periodic data

The [detection theorem](OneSided/Detection.lean) uses equal spectral moduli on each least-period return with its complexification, plus the implication from a positive ergodic distortion rate to some positive periodic rate. The proof uses [return powers](OneSided/Gelfand.lean), [ergodic decomposition](OneSided/PaperLib.lean) and [uniformization](OneSided/Periodic.lean).

[FromSplitting](OneSided/FromSplitting.lean) proves `Cocycle.equation11_of_splitting` without assuming periodic approximation or a positive-measure cone block. It takes measurable forward and inverse steps, the [two-sided Lyapunov splitting in projection form](OneSided/Splitting.lean) for the conjugation cocycle, [local Hölder comparisons](OneSided/Comparison.lean), contracting orbit cores, cyclic shadowing and the least-period hypothesis. A [fixed-frame Hölder bound](OneSided/GlobalHolder.lean) gives both measurability and the comparison data in that special case.

The proof identifies the [norm of conjugation](OneSided/Adjoint.lean) with distortion, constructs [adapted heights and a return block](OneSided/Adapted.lean), controls their [tempered variation](OneSided/Tempered.lean) and [transfers a cone to a periodic orbit](OneSided/ShadowCone.lean). The two endpoint frames agree because the shadowing orbit is periodic and the reference orbit returns to the same label. The measurable splitting is still an input. [SOURCES.md](SOURCES.md) records the outstanding comparison with a two-sided Oseledets formalization.

## Remaining smooth inputs for the direct theorem

* Construct the stable derivative on its actual fibers and establish continuity of each scalar distortion function.
* Supply a trapping neighborhood and the cyclic structure of a source basic set. The [spectral input](OneSided/Spectral.lean) includes relative mixing of the return on one cyclic piece.
* Construct proper intrinsic leaves with minimizing segments, contracting orbit brackets, volume data and local holonomy boxes. [ChangeOfVariables](OneSided/ChangeOfVariables.lean) supplies a separate constructor for the branch estimate under smooth coordinate and density hypotheses.
* Realize the local Jacobian samples, cutoff transport and weak Poincaré inequality. Construct admissible prefixes and prove the extension, displacement continuity, track and local disk hypotheses in [Transport](OneSided/Continuation.lean). The segment estimate is a theorem derived from these data.

## Build and verify

For **(1.1) alone**, use the checked-in Lean 4.36.0 toolchain and manifest.

```sh
lake exe cache get
lake build OneSided.Subexponential
lake env lean -DwarningAsError=true CheckEq11.lean
lake env lean -DwarningAsError=true Shear.lean
```

For all routes and kernel replay, run the following commands.

```sh
(cd Vendor && sha256sum -c SHA256SUMS)
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env bash replay.sh --vendor
```

[Audit.lean](Audit.lean) typechecks the open-set conclusion and checks every declaration from the project modules and the shared Jacobian module for unsafe declarations and unexpected axioms. It also traces the actual proof terms of the direct route and of the optional periodic arguments. The replay script runs Lean's kernel checker separately on each project module and the shared Jacobian module. The optional `--vendor` flag adds the imported PaperLib and TauCeti sources. See [verification.txt](verification.txt) for the local run.

## Dependencies and license

[Lean 4 Mathlib](https://github.com/leanprover-community/mathlib4) and [lean4-smooth-dynamics](https://github.com/jiesongzhang/lean4-smooth-dynamics) are pinned by Lake. [Vendor](Vendor/README.md) preserves the upstream code, revisions, checksums and licenses of the ergodic theory imports. Repository code is available under [Apache-2.0](LICENSE). Development and verification used OpenAI Codex.
