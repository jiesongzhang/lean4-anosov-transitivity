# On Anosov diffeomorphisms with subexponential distortion

[中文说明](README.zh.md) · [Block chart test](CheckBlockCharts.lean) · [Transitivity test](CheckTransitivity.lean) · [Direct mixing test](CheckDirectMixing.lean) · [Sources](SOURCES.md) · [Audit](Audit.lean) · [GitHub Actions](https://github.com/jiesongzhang/lean4-anosov-transitivity/actions/workflows/lean.yml)

This is a **partial Lean 4 formalization** of [JZM:2612.0003v1](https://jiesongzhang.github.io/jzm/2612.0003v1/). The main input is the uniform subexponential distortion limit (1.1). With explicit leaf geometry for a positive iterate, Lean proves topological mixing without any cyclic decomposition or periodic approximation. Separate results establish the polynomial product estimate and the abelian Lie algebra conclusion under geometric and analytic hypotheses. **The full classification in Theorem A remains open in Lean.**

## Distortion hypothesis and conditional results

Let $f$ be a homeomorphism of a compact connected metric space and let $A$ be an invertible real linear cocycle with continuous finite-time distortion functions. Write $A_n(x)$ for the product over the orbit segment starting at $x$. For the stable derivative, the hypothesis is

$$
K_s(n)=\sup_{x\in M}\bigl(\lVert A_n(x)\rVert\,\lVert A_n(x)^{-1}\rVert\bigr),
\qquad \lim_{n\to\infty}\frac{\log K_s(n)}{n}=0. \tag{1.1}
$$

Both norms use the same segment. The supremum is taken at exactly time $n$. No rate assumption is imposed on the other bundle.

### From local derivatives to a local product

[CheckBlockCharts.lean](CheckBlockCharts.lean) tests this route separately. Let $g$ be a homeomorphism of a compact metric space. [BlockCharts](OneSided/BlockCharts.lean) gives centered coordinates in finite-dimensional real spaces $S\times U$, local chart and lifting bounds $A,B$, and differentiable expressions for one step between nearby charts. Near each $(x,gx,0)$ the derivative error relative to $P\oplus Q$ tends to zero, with $\lVert P\rVert,\lVert Q^{-1}\rVert\le a$ and a tolerance $b>0$ such that $q=a+b<1$.

* [Solving for the outgoing stable and incoming unstable coordinates](OneSided/CrossPerturbation.lean) gives a contraction on a uniform box. On a half-line the [sequence equations](OneSided/CrossSequence.lean) yield local graphs. On the integers they give [two-sided shadowing](OneSided/CrossShadowing.lean) and [expansivity](OneSided/CrossExpansive.lean).
* [Quantitative closing](OneSided/CrossClosing.lean) gives constants $K,\delta>0$. For $n>0$ and $d(g^nx,x)<\delta$ there is a point $p$ with $g^np=p$ and $d(g^ix,g^ip)\le K d(g^nx,x) q^{\min(i,n-i)}$ for $0\le i\le n$. The least period may divide $n$.
* If $g$ and $g^{-1}$ are locally Lipschitz, $Aq^N B<1$ for large $N$ suffices for [both intrinsic path metrics](OneSided/BlockPowers.lean). The bound holds eventually since $q<1$. `BlockCharts.original_product` identifies the carriers with the full stable sets of $g$ and proves the local product at arbitrarily small intrinsic scales. This construction is independent of (1.1) and of any measure.
* [The horizontal derivative of the coordinate iterate](OneSided/BlockDerivative.lean) is the ordered product of the stable blocks. [One-step continuity in local isometric frames](OneSided/LocalFrames.lean) gives continuity of every finite-time distortion function. For a nontrivial connected space with its Borel structure and nonzero $S$, (1.1) for this derivative and measured slides for the selected power give [transitivity](OneSided/BlockPowers.lean) and [mixing](OneSided/BlockMixing.lean) of $g$. Only the stable derivative enters (1.1).

There is an [independent conservative case](OneSided/ConservativeMixing.lean). Two-sided shadowing and a finite invariant measure positive on every nonempty open set imply mixing on a connected space. With expansivity, periodic points are dense. The block charts supply both dynamical properties. This proof needs neither measured slides nor distortion estimates.

### Direct mixing

[DirectMixing.lean](OneSided/DirectMixing.lean) proves **`mixing_of_zero_rate`**. Take the same `LeafGeometry` as in the transitivity theorem below and assume $N>0$. Given nonempty open sets $U,V$, for **every sufficiently large** $n$ there is an $x\in U$ with $f^n x\in V$. [CheckDirectMixing.lean](CheckDirectMixing.lean) spells out the quantifiers. The varying-fiber version is `mixing_of_intrinsic_zero_rate`. [MeasuredMixing.lean](OneSided/MeasuredMixing.lean) gives the corresponding theorem for graph boxes and measured slides.

The step from transitivity to mixing has its own theorem, `OrbitBrackets.mixing_of_transitive`. It replaces the use of cyclic decomposition in §6.2 with a direct argument.

1. Join long orbit segments whose successive endpoints lie near the same point. Choose a return time $p$ at the source. The set reachable in a multiple of $p$ is open and closed. Indeed, near any endpoint we may repeat a local return $p$ times and perturb its last endpoint. Connectedness gives every point.
2. Choose a final segment of each residue modulo $p$. Padding at the source with the original return realizes all sufficiently large lengths.
3. Trace the two endpoints by a genuine orbit. Splicing at time $n$ moves the starting point by at most $\gamma\tau^n$. Reserving $2\gamma\tau^n$ suffices when each segment of length $m$ has $\tau^m\le 1/2$. Uniform forward shrinking controls the far endpoint.

### Classification steps and their inputs

| Manuscript | Checked implication | Inputs still required |
|---|---|---|
| [Lemma 7.1](OneSided/PathIndependence.lean) | Expansivity gives local equality of two transports at a coincidence. Connectedness gives global equality and the slice inverse identity. | The transports, their local plaque and track bounds, and the product covering construction. |
| [Proposition 7.2](OneSided/PolynomialProduct.lean) | `LiftedProduct.polynomial_of_eq11` proves (7.2), both projection inequalities and a polynomial bound on the sum of the two leaf distances. | A metric cover with a product bracket, a short projection estimate, and radial profiles with local energy and inradius bounds. The cover argument uses `CoverCharts` without a proper repeller. |
| [Lemma 8.1 and Proposition 8.2](OneSided/ModelSpectrum.lean) | `translation_bound_of_local` integrates the local estimate and chains unit translations. `model_average_cutoff` gives (8.4) under its stated hypotheses. `model_modulus_of_eq11` proves separation of supports, compares growth and forces equality of the stable moduli. | `ModelComparison` includes (8.2)–(8.5) and volume scaling. The first two auxiliary theorems supply parts of these inputs separately. The smooth estimates, slow vector and identification of the spectrum remain to be constructed. |
| [Section 8.4](OneSided/AbelianModel.lean) | The generalized eigenspace product rule puts the derived algebra in the unstable space. Contraction and discreteness force lattice commutators to vanish. Compact representatives and nilpotence give an abelian Lie algebra. | The nilpotent model, logarithm identities, lattice, complexification data and contraction on the unstable subspace. |

[ModelRigidity.lean](OneSided/ModelRigidity.lean) connects the last two steps in **`abelian_model_of_eq11`**. The logarithmic rates in the energy bound come from the same list of moduli used to classify eigenvalues of the bracket-preserving operator. The proof concludes equality of these moduli and `IsLieAbelian L`. Hammerlindl’s classification theorem, construction of the lifted conjugacy and descent to a free finite affine quotient of a torus are outside this development.

### Transitivity alone

[Direct.lean](OneSided/Direct.lean) proves **`transitive_of_zero_rate`**. In addition to (1.1), give [`LeafGeometry`](OneSided/LeafCore.lean) for an iterate $g=f^N$ with the envelope $D_j=\max_{0\le i\le Nj} K_s(i)$. The conclusion of `hit_of_zero_rate` is that for every pair of nonempty open sets $U,V$ there exist $n\ge 0$ and $x\in U$ such that $f^n x\in V$. The proof also works with [intrinsic products on different fibers](OneSided/FiberProducts.lean).

```lean
import OneSided.Direct
open OneSided

#check transitive_of_zero_rate
#check hit_of_zero_rate
#check transitive_of_intrinsic_zero_rate
#print axioms transitive_of_zero_rate
```

[CheckTransitivity.lean](CheckTransitivity.lean) unfolds the limit and the open-set assertion. It fails if the spectral or mixing modules, the periodic proof or the external ergodic libraries are imported.

[Pointwise.lean](OneSided/Pointwise.lean) also proves that if $n^{-1}\log K(A_n(x))\to0$ for **every** $x$, then (1.1) holds. For a fixed tolerance, continuity and compactness bound the lengths of the good blocks needed at different points. Subadditivity combines the blocks with a bounded remainder. The corresponding transitivity theorem is `transitive_of_pointwise_zero`. Exact conformality, $\log K(A_1(x))=0$ at every point, gives `transitive_of_zero_step`.

### Building the leaves from orbit estimates

[CheckAtlas.lean](CheckAtlas.lean) tests the following results without the periodic route, ergodic theory imports, spectral decomposition or mixing.

* [`transitive_or_repeller_of_topologicalAnosov`](OneSided/TopologicalSource.lean) uses only two-sided expansivity and two-sided shadowing of a homeomorphism on a nonempty compact metric space. It gives transitivity or a proper repeller with a strict inverse trapping neighborhood and arbitrarily late relative backward visits.
* The two [`OrbitRates`](OneSided/OrbitDistance.lean) describe exponential contraction of pairs on orbit cores and a Lipschitz bound for the opposite map. Given these rates, [one intersection scale](OneSided/FixedScale.lean) suffices for canonical coordinates and two-sided shadowing via Bowen–Walters. The radii may differ. Only one bundle carries a distortion restriction.
* [Local graph boxes](OneSided/GraphBox.lean) and the SmoothDynamics stable graph theorem give uniformly short arcs in orbit cores. Short arcs may also be supplied directly. On the full forward asymptotic class $W^s(x)$ minimize $L$ over paths $c$ joining the endpoints with $\operatorname{Lip}(g^n\circ c)\le\theta^n L$ for every $n\ge0$. [Compactness](OneSided/OrbitLimits.lean) gives attainment. [Closed balls are compact and minimizing segments exist](OneSided/LeafBalls.lean). [Length comparison](OneSided/LeafVariation.lean) proves that intrinsic and ambient variations agree for every leaf-continuous curve, and the metric equals the least ambient length. Length uses `eVariationOn`. Identification with an integral of smooth speed is a separate question.
* [Local products](OneSided/IntrinsicBoxes.lean) exist at arbitrary intrinsic radii and are unique at sufficiently small radii. On a nontrivial compact connected space [every stable leaf realizes every nonnegative radius](OneSided/StablePartners.lean). These results require no repeller, cocycle or transport hypotheses.
* [Backward volume](OneSided/AtlasVolume.lean) uses both leaf distances to obtain boxes, measurable balls and shrinking tracks. One-step change of variables gives finiteness of all pullbacks. Separately, [local metric and density bounds](OneSided/LocalVolume.lean) yield positive finite ball volumes, doubling and integrability. The critical diameter estimate also requires cutoff transport and the weak mean inequality. This last constructor is available for checking the local energy hypotheses.
* [`transitive_of_measured_graphs`](OneSided/MeasuredCharts.lean) combines the two sets of rates and graph boxes, a single intersection scale, (1.1) and `MeasuredSlides`. The latter still asks for measured disks, slide Jacobian and branch estimates, local projections and first-contact `Transport` data for each hypothetical proper repeller. The measured system uses the original space and map.

**Logical scope.** [Scope.lean](OneSided/Scope.lean) proves that with the orbit and leaf inputs and (1.1) fixed, `Nonempty (MeasuredSlides …)` is equivalent to transitivity of the chosen iterate $g=f^N$. In the reverse direction there are no proper repellers to index the data. This explains why an independent smooth construction remains essential. The proof of transitivity does not use the reverse implication.

### Why no spectral input is needed

1. Choose a [minimal nonempty closed invariant union of stable sets](OneSided/MinimalSaturated.lean) $K$. Compactness and the backward contraction of orbit brackets give [uniform forward convergence](OneSided/CoreDecay.lean) on stable orbit cores.
2. Fix $p\in K$. Let $L_p$ consist of points $x$ such that arbitrarily long orbit segments in $K$ start in any neighborhood of $x$ and end in any neighborhood of $p$. The set contains a backward accumulation point of $p$ and is closed and invariant. To see that it is stable-saturated, let $y$ be forward asymptotic to $x$. At a large intermediate time $m$, splice the old segment with the orbit of $y$ using a bracket. Backward contraction puts the new starting point near $y$. Uniform forward convergence puts the new endpoint near $p$ when the remaining length is large. The new segment lies in $K$ by stable saturation. Thus $L_p=K$ by minimality. This proves [arbitrarily late relative visits](OneSided/LateVisits.lean).
3. Brackets also give a [strict inverse trapping neighborhood](OneSided/CoreTrap.lean) of $K$. If $K$ is proper we obtain a repeller with exactly the visit property used by the volume argument. Otherwise the visits already give transitivity. [Source.lean](OneSided/Source.lean) proves this alternative.
4. The [geometric exclusion](OneSided/LeafCore.lean) eliminates the proper case under (1.1). Transitivity passes from the iterate to $f$.

### Alternative proof with cyclic source data

[Subexponential.lean](OneSided/Subexponential.lean) retains `mixing_of_eq11` and `transitive_of_eq11` for `GeometricInputs`. This version asks for dimension at least two, a positive iterate, its [cyclic source data](OneSided/Spectral.lean) and its leaf geometry. [CheckEq11.lean](CheckEq11.lean) tests this conclusion for every sufficiently large time.

## Ways to verify and transport (1.1)

| Result | Lean declaration |
|---|---|
| The limit in (1.1) is equivalent to subexponential growth of the running maximum. | `Cocycle.equation11_iff` |
| For each $\varepsilon>0$ a single length $n>0$ with $\log K_s(n)<\varepsilon n$ suffices. The length is uniform in $x$. | `Cocycle.equation11_iff_good_lengths` |
| Testing along multiples of any fixed positive integer suffices. | `Cocycle.equation11_iff_multiples` |
| Uniform quasiconformality or a uniform polynomial bound implies (1.1). | `Cocycle.equation11_of_bounded`, `Cocycle.equation11_of_polynomial` |
| [Varying fibers](OneSided/FiberProducts.lean) admit the intrinsic formulation. Pointwise isometric frames preserve each distortion and need no regularity. | `mixing_of_intrinsic_eq11`, `FiberCocycle.framed_Ks`, `mixing_of_fiber_eq11` |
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

* Starting from a smooth Anosov splitting, construct `BlockCharts`, prove local Lipschitz bounds in both time directions and identify the horizontal blocks with the stable tangent derivative in adapted norms. Verify one-step continuity in local isometric frames. [InvariantSubspaces](OneSided/InvariantSubspaces.lean) also treats restrictions in a fixed ambient Hilbert space with continuous orthogonal projections.
* Construct the measured disks and local holonomy estimates on the resulting leaves. [ChangeOfVariables](OneSided/ChangeOfVariables.lean) supplies a separate constructor for the branch estimate under smooth coordinate and density hypotheses.
* Realize the local Jacobian samples, cutoff transport and weak Poincaré inequality. Construct admissible prefixes and prove the extension, displacement continuity, track and local disk hypotheses in [Transport](OneSided/Continuation.lean). The segment estimate is a theorem derived from these data.

## Build and verify

To check the direct arguments starting from **(1.1)**, use the checked-in Lean 4.36.0 toolchain and manifest.

```sh
lake exe cache get
lake build OneSided.BlockPowers OneSided.CrossExpansive
lake env lean -DwarningAsError=true CheckBlockCharts.lean
lake build OneSided.Direct
lake env lean -DwarningAsError=true CheckTransitivity.lean
lake build OneSided.DirectMixing
lake env lean -DwarningAsError=true CheckDirectMixing.lean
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

[Audit.lean](Audit.lean) typechecks the open-set conclusion and checks every declaration from the project modules and the three shared SmoothDynamics modules for unsafe declarations and unexpected axioms. It also traces the actual proof terms of the block product, conservative mixing, direct mixing, polynomial product, model rigidity and optional periodic arguments. The replay script runs Lean's kernel checker separately on each project module and the three shared SmoothDynamics modules. The optional `--vendor` flag adds the imported PaperLib and TauCeti sources. See [verification.txt](verification.txt) for the local run.

## Dependencies and license

[Lean 4 Mathlib](https://github.com/leanprover-community/mathlib4) and [lean4-smooth-dynamics](https://github.com/jiesongzhang/lean4-smooth-dynamics) are pinned by Lake. [Vendor](Vendor/README.md) preserves the upstream code, revisions, checksums and licenses of the topology and ergodic theory imports. Repository code is available under [Apache-2.0](LICENSE). Development and verification used OpenAI Codex.
