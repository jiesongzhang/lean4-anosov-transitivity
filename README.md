# On Anosov diffeomorphisms with subexponential distortion

[中文说明](README.zh.md) · [Theorem A](OneSided/ClosedClassification.lean) · [Expanded statement](CheckTheoremA.lean) · [Proof guide in Chinese](ProofMap.zh.md) · [Sources](SOURCES.md) · [Local verification](verification.txt)

The Lean 4 theorem `OneSided.AnosovSplitting.theoremA` proves mixing and the finite affine torus quotient classification in [JZM:2612.0003v1](https://jiesongzhang.github.io/jzm/2612.0003v1/). The proof concerns the original time-one map. The three inputs of [the earlier reduction](OneSided/StatementA.lean) now have proofs. For a short independent review, read `manuscriptStatement` in [CheckTheoremA.lean](CheckTheoremA.lean). It states the splitting, contraction bounds, derivative test, mixing quantifiers, integer matrix, orbit space, covering degree and conjugacy equations.

[ManifoldStatement.lean](OneSided/ManifoldStatement.lean) imports Mathlib alone. It formulates the entire result for a bundled diffeomorphism on a compact Hausdorff manifold without a chosen distance on the base. [ManifoldClassification.lean](OneSided/ManifoldClassification.lean) proves this version. It identifies orbit fibres and counts contracting and expanding roots of the same matrix with algebraic multiplicity. See [CheckManifold](CheckManifold.lean) and [CheckRootCount](CheckRootCount.lean).

[CheckClassical.lean](CheckClassical.lean) starts with forward contraction on the stable bundle and backward contraction on the unstable bundle. It only needs the stable rank bound at one point. Its conclusion gives the precise polynomial growth degree for every finite generating set of the fundamental group along with the time-one classification.

| Step | Proof used in the classification |
|---|---|
| Build local coordinates and control the invariant directions | [Local addition](OneSided/LocalAddition.lean), [Hölder frames](OneSided/BundleHolder.lean) and [auxiliary metric](OneSided/BundleMetric.lean) |
| Obtain virtual nilpotence from the growth of word balls | [Growth comparison](OneSided/GromovGrowth.lean) and [Aaron Hill's proof of Gromov's theorem](compat/README.md) |
| Realize finitely generated nilpotent groups discretely | [Finite torsion](OneSided/NilTorsion.lean), [central cyclic reduction](OneSided/NilCyclic.lean) and [polynomial coordinates](OneSided/MalcevRep.lean) |

The main result uses a finite-dimensional smooth boundaryless compact connected manifold, a compatible metric, a continuous Riemannian metric, a homeomorphism with both directions $C^2$, an invariant Anosov splitting of stable rank at least two and the distortion condition below. The formal spaces are in Lean's `Type` universe. The splitting has only complementarity, invariance and uniform hyperbolicity as fields. The optional route from periodic exponents is separate.

### How to read the conclusion

* [Expanded classification](OneSided/ExplicitClassification.lean) presents $B\in GL(m,\mathbb Z)$, with $m=\dim M$, and a free finite affine action on $(\mathbb R/\mathbb Z)^m$. The induced quotient map is conjugate to $f$. Every complex root of the characteristic polynomial of this same matrix has modulus $r$ or greater than one, for some $0<r<1$.
* [Covering projection](OneSided/TorusProjection.lean) and [normalization](OneSided/TorusNormalizer.lean) identify the fibres and the induced automorphism of the deck group. [Integral linear parts](OneSided/TorusHolonomy.lean) lifts the finite action to affine coordinates. A positive iterate centralizes all deck transformations. [Translations](OneSided/TranslationQuotient.lean) can be absorbed into the lattice when the entire action is by translations.
* [The forward unstable condition](OneSided/UnstableRestriction.lean) is equivalent to the stable condition for the inverse. The conclusion in `theoremA_unstable` gives the forward conjugacy and the common expanding modulus.
* [Dynamics before Gromov](OneSided/ContinuousDynamics.lean) includes mixing, all sufficiently large least periods in each nonempty open set and polynomial growth of the fundamental group. [Marked classification](OneSided/MarkedClassification.lean) compares two systems by their induced actions on fundamental groups.
* [Geometric estimates](OneSided/ManuscriptGeometry.lean) give the subpower path bound and polynomial bounds on one universal cover. [Jordan example](CheckJordanIntegration.lean) applies the theorem to a smooth automorphism of a four-torus with unbounded stable distortion.
* [Lower regularity](OneSided/HolderClassification.lean) allows a locally Hölder first derivative. One good length at each point and each tolerance suffices.
* [Codimension one](OneSided/FranksNewhouse.lean) gives conjugacy to a hyperbolic integral matrix on the full torus, without a distortion condition. This includes the nontrivial case in dimension at most three.
* [Exact degree](OneSided/ExactDegree.lean) identifies the growth degree of the fundamental group for every finite generating set with the manifold dimension.

The formalization proves the main statement by a partially different argument. It builds its own geometric and algebraic tools. The coverage of intermediate results is described in the [proof guide](ProofMap.zh.md).

## Distortion hypothesis

Let $f$ be a homeomorphism of a compact connected metric space and let $A$ be an invertible real linear cocycle with continuous finite-time distortion functions. Write $A_n(x)$ for the product over the orbit segment starting at $x$. For the stable derivative, the hypothesis is

$$
K_s(n)=\sup_{x\in M}\bigl(\lVert A_n(x)\rVert\,\lVert A_n(x)^{-1}\rVert\bigr),
\qquad \lim_{n\to\infty}\frac{\log K_s(n)}{n}=0. \tag{1.1}
$$

Both norms use the same segment. The supremum is taken at exactly time $n$. No rate assumption is imposed on the other bundle.

### The tangent-space theorem

Start with [CheckLocalCriterion.lean](CheckLocalCriterion.lean) for transitivity and [CheckRiemannianMixing.lean](CheckRiemannianMixing.lean) for the quantifiers in the stronger conclusions. The first file checks that the proof imports neither mixing, closing, periodic detection nor the converse in `Scope`.

* [AnosovSplitting](OneSided/AnosovSplitting.lean) specifies complementary invariant subspaces $S_x,U_x$ with bounds $Cq^n$ on the stable derivative and the inverse unstable derivative. Lean identifies $S_x$ with the vectors whose forward tangent iterates tend to zero. [Reversing time](OneSided/ReverseSplitting.lean) identifies $U_x$ in the same way.
* [StableRestriction](OneSided/StableRestriction.lean) defines a linear equivalence between the actual stable subspaces. Its operator norm times the norm of its inverse is $K_s(n,x)$. [StablePowers](OneSided/StablePowers.lean) gives $K_s(f^N,n)=K_s(f,Nn)$ for $N>0$. The [limit exists](OneSided/StableLimit.lean) for a compact $C^1$ diffeomorphism even before the splitting is supplied.
* [CenteredFamily.transitive](OneSided/CenteredTransitivity.lean) uses the splitting, a compact family of adapted centered charts, the local regularity conditions below and (1.1). [CenteredFamily.mixing_of_projection](OneSided/SmoothCriterion.lean) takes local Hölder matrices for the projection onto $S$ along $U$ and a $C^1$ formula for the logarithm in fixed coordinates. If $S_x$ is a line at one point, `mixing_of_line` needs no distortion condition.
* [CenteredFamily.mixing_of_lengths](OneSided/SmoothCriterion.lean) only needs one good length $n>0$ for each point and tolerance. For all $u,v\in S_x$ at that length, require $\lVert Df_x^n u\rVert\lVert v\rVert\le e^{\varepsilon n}\lVert u\rVert\lVert Df_x^n v\rVert$. Equivalently one may use the [pointwise lower limit](OneSided/AnosovMixing.lean) of $n^{-1}\log K_s(n,x)$. Failure of mixing would force a **single** point with $\log K_s(n,x)\ge\varepsilon n$ for **every** positive $n$ and some $\varepsilon>0$.
* [CenteredFamily.consequences_of_liminf](OneSided/PointwiseCriterion.lean) combines (1.1), mixing and all sufficiently large least periods on a nontrivial space. It takes the pointwise lower limit assumption and [locally Hölder frames](OneSided/HolderFrames.lean) together with the centered chart and logarithm hypotheses. Matrix inversion gives the projection bound with the same local exponent.
* [The period conclusion](OneSided/LocalMixing.lean) on a nontrivial space says that every nonempty open set contains a point of **least** period $n$ for every sufficiently large $n$. The threshold may depend on the open set. The proof returns to the original map before prescribing periods.

### How the leaf hypotheses are discharged

The [compact frame construction](OneSided/FrameSelection.lean) permits discontinuous choices of frames. [Horizontal rotations](OneSided/RotatedCriterion.lean) make the needed coordinate functions Borel while preserving all distortions. [GraphCriterion](OneSided/GraphCriterion.lean) constructs measured slides independently for the hypothetical repeller. It uses [strict holonomy derivatives](OneSided/HolonomyDerivative.lean), [intrinsic Hausdorff area](OneSided/HausdorffArea.lean), [disk extension](OneSided/DiskExtension.lean) and a [Euclidean mean estimate](OneSided/BallPoincare.lean) transferred to [intrinsic balls](OneSided/IntrinsicMean.lean). The continuation argument now asks only for bounded displacement on each individual prefix. The former continuity condition implies this via `Transport.bounded_of_continuous`.

The next sections describe intermediate interfaces and independent routes. Their explicit geometric arguments are supplied internally in the tangent-space theorem.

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

| Stage | Formal result |
|---|---|
| Universal cover | [ProductCoverTransfer](OneSided/ProductCoverTransfer.lean) and [ProductCoverFundamental](OneSided/ProductCoverFundamental.lean) give quantitative global product bounds and global tracing for lifts. |
| Growth | [FundamentalGrowth](OneSided/FundamentalGrowth.lean) uses coding of finite orbit windows and a word-ball estimate. The result holds at every base point. |
| Algebraic realization | [ClassificationReduction](OneSided/ClassificationReduction.lean) constructs an affine action and identifies the dynamics. [DirectClassification](OneSided/DirectClassification.lean) instead matches the translation lattice first. These proofs share the geometric and spectral arguments. |
| Reduction to the torus | [VectorModelClassification](OneSided/VectorModelClassification.lean) controls the stable spectrum, and [AffineClassification](OneSided/AffineClassification.lean) gives the quotient. [TorusProjection](OneSided/TorusProjection.lean) supplies the finite covering of the original space. |
| Independent comparisons | [SpectrumBridgeCriterion](OneSided/SpectrumBridgeCriterion.lean) proves the virtual abelianness criterion. [ProductCoverCriterion](OneSided/ProductCoverCriterion.lean) classifies two systems by their induced actions on fundamental groups, with a marked uniqueness theorem. |

The proof develops an alternative to the appeal to Hammerlindl in the manuscript. It introduces no theorem asserting a conjugacy as an axiom. Earlier conditional lemmas such as [ModelRigidity](OneSided/ModelRigidity.lean) remain available as separate entry points.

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
* [`transitive_of_measured_graphs`](OneSided/MeasuredCharts.lean) combines the two sets of rates and graph boxes, a single intersection scale, (1.1) and `MeasuredSlides`. This intermediate interface takes measured disks, slide Jacobian and branch estimates, local projections and first-contact `Transport` data for each hypothetical proper repeller. The measured system uses the original space and map.

**Logical scope.** [Scope.lean](OneSided/Scope.lean) proves that with the orbit and leaf inputs and (1.1) fixed, `Nonempty (MeasuredSlides …)` is equivalent to transitivity of the chosen iterate $g=f^N$. In the reverse direction there are no proper repellers to index the data. The [independent construction](OneSided/GraphCriterion.lean) obtains the data from the analytic estimates. The converse is excluded by the proof audit.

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


## Reproducing the main theorem

Run from the project directory on Linux or WSL, with elan, Git, Python 3, Bash and `sha256sum`. Keep LF line endings when Git checks out dependencies. Allow about 20 GiB of free space for the toolchain, cache and builds.

Use the pinned Lean 4.36.0 toolchain and the committed manifest. The first command obtains dependencies. The Gromov project uses a different release, so its local working copy needs the [reviewable compatibility edits](compat/README.md). The preparation script verifies every source hash before editing. It is safe to run twice.

```bash
lake exe cache get
python3 compat/prepare_gromov.py
python3 compat/prepare_gromov.py --check
lake build
lake env bash replay.sh
```

For a shorter check after preparing dependencies, build the expanded statement and check its independent consumer.

```bash
lake build OneSided.ExplicitClassification
lake env lean -DwarningAsError=true CheckTheoremA.lean
lake env lean -DwarningAsError=true CheckGromov.lean
```

[ProofFootprint.lean](ProofFootprint.lean) follows references from compiled proof bodies. The strengthened manifold statement reaches 552 modules outside the Mathlib baseline, including 62 Gromov modules. The independent stable dynamics and local regularity proofs reach no Gromov modules.

Once built, `lake env bash replay.sh --main` checks the main statements, the growth interface, the four-dimensional example, the [axiom boundary with Mathlib](BoundaryAudit.lean) and proof dependencies. See [the boundary audit log](verification/boundary.log) for the deduplication and fresh-name checks.

The complete run includes those checks and all `Check*.lean` files, the shear calculation, [public axiom audit](Audit.lean) and [private proof dependencies](RawAudit.lean). Use `lake env bash replay.sh --tests` or `lake env bash replay.sh --kernel` to run just one stage. [ReplayClosure.lean](ReplayClosure.lean) trusts the imported Mathlib environment and rechecks the rest of the import closure, including private theorem bodies, using Lean's kernel replay API. It reports each skipped unsafe or partial implementation and fails if a theorem is skipped.

## Dependencies and license

See [sources](SOURCES.md), [vendored modules](Vendor/README.md) and [Gromov compatibility](compat/README.md) for upstream revisions and licensing. The project's original code is available under [Apache-2.0](LICENSE). The local build and verification record applies to this snapshot only.
