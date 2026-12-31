# 单侧次指数畸变与 Anosov 拓扑分类

[English](README.md) · [主定理](OneSided/ClosedClassification.lean) · [独立陈述](CheckTheoremA.lean) · [证明路线](ProofMap.zh.md) · [外部来源](SOURCES.md) · [验证记录](verification.txt)

本项目用 Lean 4 证明了 [JZM:2612.0003v1](https://jiesongzhang.github.io/jzm/2612.0003v1/) 的定理 A。入口是 `OneSided.AnosovSplitting.theoremA`。结论同时给出原映射 $f$ 的拓扑混合、同维环面的有限自由仿射商、拓扑共轭和稳定特征值等模。

[ManifoldStatement.lean](OneSided/ManifoldStatement.lean) 只导入 Mathlib。它直接用微分同胚和两个环境导数写出定理 A，无需给底空间选择距离。[ManifoldClassification.lean](OneSided/ManifoldClassification.lean) 证明这个版本，同时给出轨道纤维和同一矩阵的收缩及扩张根数，按代数重数计。见[独立检查](CheckManifold.lean)和[根数检查](CheckRootCount.lean)。

**独立核对建议先看 [CheckTheoremA.lean](CheckTheoremA.lean) 的 `manuscriptStatement`。** 它逐项列出切空间分解、导数不变性、收缩与扩张的量词、式 (1.1)、整数矩阵的特征多项式、商空间、有限覆盖和共轭方程。旧版的三个额外前提保留在 [theoremA_of_inputs](OneSided/StatementA.lean)，以便复查各步骤。主定理已经给出这三项的证明。

| 原有前提 | 证明入口 |
|---|---|
| 适配图册及局部正则性 | [公共局部对数](OneSided/LocalAddition.lean)、[Hölder 标架](OneSided/BundleHolder.lean)、[辅助度量](OneSided/BundleMetric.lean) |
| 多项式增长推出虚幂零 | [字球比较](OneSided/GromovGrowth.lean) 接入 [Aaron Hill 的 Gromov 证明](compat/README.md) |
| 有限生成幂零群的有限核离散表示 | [挠群有限性](OneSided/NilTorsion.lean)、[中心循环商](OneSided/NilCyclic.lean)、[多项式坐标](OneSided/MalcevRep.lean) |

主定理假设在有限维、紧、连通、无边界的光滑流形上，给定相容的距离与连续黎曼度量，$f$ 和逆映射均为 $C^2$，存在 Anosov 分解，稳定秩至少为二，且满足下方的式 (1.1)。形式化采用 Lean 的 `Type` 宇宙。分解只含互补、两个方向的不变性及一致双曲估计。

[CheckClassical.lean](CheckClassical.lean) 采用稳定向前、不稳定向后收缩的双曲估计，只在一点要求稳定秩至少为二。结论同时给出任意有限生成集下的字球精确增长次数与时间一的分类。

### 从哪里复核关键结论

* [展开的分类结论](OneSided/ExplicitClassification.lean) 给出 $m=\dim M$ 和 $B\in GL(m,\mathbb Z)$，并直接使用这个矩阵的特征多项式刻画谱。所有根的模等于同一个 $r\in(0,1)$ 或大于一。
* [有限覆盖](OneSided/TorusProjection.lean) 计算各纤维基数。[正规化](OneSided/TorusNormalizer.lean)和[线性部分](OneSided/TorusHolonomy.lean)给出有限作用的整可逆线性部及其与某个正迭代的交换关系。若作用全为平移，可以[更换格子](OneSided/TranslationQuotient.lean)消去有限商。
* [不稳定方向](OneSided/UnstableRestriction.lean)直接使用 $Df^n|_{E^u}$。入口 `theoremA_unstable` 给出原映射的正向共轭及公共扩张模。
* [混合、最小周期与基本群增长](OneSided/ContinuousDynamics.lean)独立于 Gromov 定理。另有[两个系统的带标记分类](OneSided/MarkedClassification.lean)。
* [几何估计](OneSided/ManuscriptGeometry.lean)在同一万有覆盖上得到路径输运与两条叶方向的多项式估计。[Jordan 例子](CheckJordanIntegration.lean)把主定理用于一个稳定畸变无界的四维环面自同构。
* [较低正则性](OneSided/HolderClassification.lean)允许正向一阶导数局部 Hölder 连续。每个点和每个精度只需找到一个好长度。
* [余维一](OneSided/FranksNewhouse.lean)或非平凡、维数至多三时，直接得到标准环面上的双曲整矩阵，无需畸变条件。
* [精确增长次数](OneSided/ExactDegree.lean)给出基本群在任意有限生成集下的字球增长次数，恰为流形维数。

形式化有若干步骤另取证明。论文中间命题的对应范围见[证明路线](ProofMap.zh.md)。

## 畸变条件

设 $f$ 是紧连通度量空间上的同胚，$A$ 为可逆实线性余循环，各时刻的畸变函数连续。目标应用取 $A_n(x)=Df_x^n|_{E^s_x}$，假设

$$
K_s(n)=\sup_{x\in M}\bigl(\lVert A_n(x)\rVert\,\lVert A_n(x)^{-1}\rVert\bigr),
\qquad \lim_{n\to\infty}\frac{\log K_s(n)}{n}=0. \tag{1.1}
$$

两项范数取自同一条长度恰为 $n$ 的轨道段。另一方向不加指数条件。

### 从切空间出发的主定理

只看传递性，可读 [CheckLocalCriterion.lean](CheckLocalCriterion.lean)。它单独检查证明没有导入混合性、闭合引理、周期指数判据或 `Scope` 中的反向蕴含。更强结论的完整量词在 [CheckRiemannianMixing.lean](CheckRiemannianMixing.lean)。

* [AnosovSplitting](OneSided/AnosovSplitting.lean) 给出切空间上的互补不变分解 $S_x\oplus U_x$，稳定方向正向收缩和不稳定方向反向收缩的上界均可取 $Cq^n$。Lean 证明 $S_x$ 恰好由满足 $\lVert Df_x^n v\rVert\to0$ 的向量组成，并通过[反转时间](OneSided/ReverseSplitting.lean)刻画 $U_x$。
* [StableRestriction](OneSided/StableRestriction.lean) 在实际稳定子空间之间定义导数的限制及其逆。两者的算子范数之积记为 $K_s(n,x)$。[StablePowers](OneSided/StablePowers.lean) 证明 $N>0$ 时 $K_s(f^N,n)=K_s(f,Nn)$。对紧流形上的 $C^1$ 微分同胚，最大畸变的[对数增长率存在](OneSided/StableLimit.lean)，这一结论可先于双曲分解证明。
* [CenteredFamily.transitive](OneSided/CenteredTransitivity.lean) 从分解、适配图册的局部条件和式 (1.1) 得到传递性。[CenteredFamily.mixing_of_projection](OneSided/SmoothCriterion.lean) 使用沿 $U$ 投向 $S$ 的局部 Hölder 矩阵和固定坐标内的 $C^1$ 对数映射公式。如果某一点的 $S_x$ 是一维，`mixing_of_line` 无需任何畸变假设。
* [CenteredFamily.mixing_of_lengths](OneSided/SmoothCriterion.lean) 只要求对每个 $x$、每个 $\varepsilon>0$ 能选到一个正整数 $n$，使所有 $u,v\in S_x$ 满足 $\lVert Df_x^n u\rVert\lVert v\rVert\le e^{\varepsilon n}\lVert u\rVert\lVert Df_x^n v\rVert$。也可以用 $n^{-1}\log K_s(n,x)$ 的[逐点下极限](OneSided/AnosovMixing.lean)为零。若混合性失败，则存在**同一个** $x$ 和 $\varepsilon>0$，使**每个**正整数 $n$ 都满足 $\log K_s(n,x)\ge\varepsilon n$。
* [CenteredFamily.consequences_of_liminf](OneSided/PointwiseCriterion.lean) 在非平凡空间上，从逐点下极限为零及上述图册和对数的局部条件，同时推出式 (1.1)、混合性和最小周期结论。[局部 Hölder 标架](OneSided/HolderFrames.lean)的正向矩阵经求逆即可给出同指数的稳定投影估计，无需另给逆矩阵的一致界。
* [周期点结论](OneSided/LocalMixing.lean) 在非平凡空间上给出更精确的量词。对任一非空开集 $O$，存在 $N(O)$，使每个 $n\ge N(O)$ 都是 $O$ 内某一点对原映射的**最小周期**。

### 主定理如何构造叶上的数据

[紧标架族](OneSided/FrameSelection.lean) 允许不连续地选取标架。[水平标架旋转](OneSided/RotatedCriterion.lean) 保持每一时刻的畸变，并使所需坐标可测。[GraphCriterion](OneSided/GraphCriterion.lean) 对反证中假设存在的真排斥子构造滑移数据。这里用到[滑移的严格导数](OneSided/HolonomyDerivative.lean)、[叶上 Hausdorff 面积](OneSided/HausdorffArea.lean)、[圆盘延拓](OneSided/DiskExtension.lean)和从[欧氏球均值估计](OneSided/BallPoincare.lean)到[内在球](OneSided/IntrinsicMean.lean)的换元。延拓论证只需每段已定义滑移的位移有界。原先的连续性假设可通过 `Transport.bounded_of_continuous` 推出这一点。

下文保留了分步定理和独立路线。分步定理中显式出现的叶几何输入，在上述主定理中由局部条件构造。

### 从局部导数得到局部乘积

[CheckBlockCharts.lean](CheckBlockCharts.lean) 单独检验这条路线。设 $g$ 是紧度量空间上的同胚。[BlockCharts](OneSided/BlockCharts.lean) 给出以各点为中心的有限维实坐标 $S\times U$、坐标与提升的局部界 $A,B$，以及相邻坐标系中的单步可微表达。在每个 $(x,gx,0)$ 附近，导数与分块映射 $P\oplus Q$ 之差的范数趋于零。假设 $\lVert P\rVert,\lVert Q^{-1}\rVert\le a$，取容差 $b>0$ 使 $q=a+b<1$。

* 给定当前稳定坐标和下一时刻的非稳定坐标，[解出另外两个坐标](OneSided/CrossPerturbation.lean)，得到统一坐标盒上的压缩映射。[序列方程](OneSided/CrossSequence.lean) 在半条轨道上给出局部图，在双向无穷轨道上给出[双侧跟踪](OneSided/CrossShadowing.lean)与[扩张性](OneSided/CrossExpansive.lean)。
* [定量闭引理](OneSided/CrossClosing.lean) 给出 $K,\delta>0$。若 $n>0$ 且 $d(g^n x,x)<\delta$，则存在点 $p$ 满足 $g^np=p$，使每个 $0\le i\le n$ 都满足 $d(g^ix,g^ip)\le K d(g^nx,x) q^{\min(i,n-i)}$。这里最小周期可以是 $n$ 的真因子。
* 再假设 $g$ 和 $g^{-1}$ 局部 Lipschitz。由 $q<1$，对充分大的 $N$ 自动有 $Aq^N B<1$，从而能为 $g^N$ [构造正反两套叶内距离](OneSided/BlockPowers.lean)。`BlockCharts.original_product` 证明对应的稳定集恰是原映射 $g$ 的完整稳定集，并在任意小的叶内尺度上得到局部乘积。这一步不需要式 (1.1) 或测度。
* [坐标迭代的水平导数](OneSided/BlockDerivative.lean) 等于沿轨道的稳定块有序乘积。[局部等距标架中单步矩阵的连续性](OneSided/LocalFrames.lean) 推出每个固定时间的畸变函数连续。若空间非平凡、连通，取 Borel 可测结构且 $S$ 非零，再给出该导数的式 (1.1) 和选定迭代上的测度滑移数据，即得原映射的[拓扑传递性](OneSided/BlockPowers.lean)与[混合性](OneSided/BlockMixing.lean)。式 (1.1) 只施加在稳定方向上。

[保守情形](OneSided/ConservativeMixing.lean) 有独立证明。在连通空间上，双侧跟踪加上满支撑有限不变测度就推出混合性。再有扩张性，还能得到周期点稠密。这里的分块坐标已经给出了跟踪与扩张性，整条证明无需测度滑移或畸变假设。

### 不用谱分解的混合性证明

[DirectMixing.lean](OneSided/DirectMixing.lean) 的 **`mixing_of_zero_rate`** 使用下文传递性定理中的 `LeafGeometry`，并要求 $N>0$。对任意非空开集 $U,V$，**每个充分大的** $n$ 都有 $x\in U$ 使得 $f^n x\in V$。[独立测试](CheckDirectMixing.lean) 展开了式 (1.1) 和结论中的全部量词。`mixing_of_intrinsic_zero_rate` 允许纤维随底点变化。[MeasuredMixing.lean](OneSided/MeasuredMixing.lean) 把这一结论接到局部图和带测度的滑移数据。

从传递性到混合性的步骤单独写成了 `OrbitBrackets.mixing_of_transitive`。它给出正文 §6.2 中循环分解论证的一个替代证明。

1. 把相邻端点落在同一个小球里的长轨道段接起来。固定起点的一次近似返回时间 $p$。用 $p$ 的整数倍时间可以到达的点集既开又闭，因为在任意终点都可以重复 $p$ 次局部近似返回，最后一次允许微调终点。连通性说明这个集合是全空间。
2. 末段的长度取遍模 $p$ 的余数，在起点重复原来的近似返回，便能实现所有充分大的总长度。
3. 用真轨道跟踪两个端点。在时刻 $n$ 拼接，起点偏移至多 $\gamma\tau^n$。每一段的长度 $m$ 都满足 $\tau^m\le1/2$，因而预留 $2\gamma\tau^n$ 的误差就够了。正向一致收缩控制终点。

### 分类部分的证明范围

| 步骤 | 已形式化的内容 |
|---|---|
| 万有覆盖 | [乘积估计](OneSided/ProductCoverTransfer.lean)、[提升的轨道跟踪](OneSided/ProductCoverFundamental.lean) |
| 基本群 | [基本群增长](OneSided/FundamentalGrowth.lean)从有限轨道编码推出所有基点的多项式增长 |
| 仿射实现 | [第一种证明](OneSided/ClassificationReduction.lean)构造仿射作用再匹配轨道，[第二种证明](OneSided/DirectClassification.lean)先匹配平移格子再证明所有覆叠变换仿射 |
| 稳定谱与交换性 | [谱比较](OneSided/VectorModelClassification.lean)给出等模性和李代数交换性，[仿射商](OneSided/AffineClassification.lean)与[有限覆盖](OneSided/TorusProjection.lean)给出原系统上的结论 |
| 不依赖两条群论结果的判据 | [虚交换判据](OneSided/SpectrumBridgeCriterion.lean)和[基本群诱导作用判据](OneSided/ProductCoverCriterion.lean) |

论文在第 7 节末引用 Hammerlindl 的分类判据。本工程给出另一条证明路线，具体依赖见[说明](ProofMap.zh.md)。

### 只证明拓扑传递性

[Direct.lean](OneSided/Direct.lean) 中的 **`transitive_of_zero_rate`** 从式 (1.1) 和迭代 $g=f^N$ 的 [`LeafGeometry`](OneSided/LeafCore.lean) 推出原映射的传递性。这里 $D_j=\max_{0\le i\le Nj}K_s(i)$。`hit_of_zero_rate` 的结论是对任意两个非空开集 $U,V$，存在 $n\ge 0$ 和 $x\in U$ 使得 $f^n x\in V$。也可直接使用[不同纤维之间的内在乘积](OneSided/FiberProducts.lean)。

```lean
import OneSided.Direct
open OneSided

#check transitive_of_zero_rate
#check hit_of_zero_rate
#check transitive_of_intrinsic_zero_rate
#print axioms transitive_of_zero_rate
```

[独立测试](CheckTransitivity.lean) 展开极限和开集命中结论。若导入谱分解、混合性、周期点路线或外部遍历论模块，测试就会失败。

[Pointwise.lean](OneSided/Pointwise.lean) 还证明了逐点版本。若对**每个** $x$ 都有 $n^{-1}\log K(A_n(x))\to0$，则固定精度后，连续性和紧性给出各点所需轨道段长度的统一上界。次可加性将这些轨道段拼接起来，剩余段长度有界，从而得到 (1.1)。相应的传递性定理是 `transitive_of_pointwise_zero`。若每一步都有 $\log K(A_1(x))=0$，可使用 `transitive_of_zero_step`。

### 从轨道条件构造稳定叶

[CheckAtlas.lean](CheckAtlas.lean) 单独检查下列定理。这条路线使用 PaperLib 的拓扑动力系统模块，不依赖遍历分解、Kalinin 周期逼近、混合性或谱分解。

* [拓扑二择一](OneSided/TopologicalSource.lean) 只假设非空紧致度量空间上的同胚有双侧扩张性和双侧跟踪性。`transitive_or_repeller_of_topologicalAnosov` 证明它拓扑传递，或存在带严格反向捕获邻域和任意晚相对访问性质的真排斥子。
* [固定尺度交会](OneSided/FixedScale.lean) 允许正反向轨道核的半径不同。假设两个方向都有 [`OrbitRates`](OneSided/OrbitDistance.lean) 的环境距离估计，邻近点对应的轨道核在这两个固定半径下相交。紧性、扩张性与 Bowen–Walters 定理给出双侧跟踪性。这里反向只要求双曲性估计，没有加反向畸变条件。
* [局部图](OneSided/GraphBox.lean) 借助 SmoothDynamics 的稳定图定理产生轨道核内的一致短弧。也可以直接给短弧条件。对完整的正向渐近类 $W^s(x)$，在连接两点的路径 $c$ 上最小化满足 $\operatorname{Lip}(g^n\circ c)\le\theta^n L$ 对所有 $n\ge0$ 成立的 $L$。[紧性](OneSided/OrbitLimits.lean) 保证最小值取到。[叶闭球紧且存在极小线段](OneSided/LeafBalls.lean)。[长度定理](OneSided/LeafVariation.lean) 证明叶内连续曲线的内在总变差与环境总变差相等，叶距离就是最小环境长度。这里用的是 `eVariationOn`，尚未和光滑曲线的弧长积分对接。
* [局部乘积](OneSided/IntrinsicBoxes.lean) 给出两侧任意小内在叶球的交会及充分小尺度下的唯一性。在至少有两点的紧连通空间上，[每一条稳定叶都有不同于中心的点，并实现任意非负半径](OneSided/StablePartners.lean)。这些结论不使用排斥子、余循环或滑移数据。
* [反向体积](OneSided/AtlasVolume.lean) 由两个方向的内在距离得到盒子、球的可测性和轨迹收缩，由一步换元上界得到任意次拉回的有限性。[局部体积](OneSided/LocalVolume.lean) 从局部度量与密度比较推出正性、有限性、倍增及可积性。另给截断函数的传输条件及弱 Poincaré 均值估计后，可推出临界直径界。该构造可以用来验证局部能量条件，尚未在光滑叶上构造这些截断函数。
* [`transitive_of_measured_graphs`](OneSided/MeasuredCharts.lean) 将两侧轨道估计、局部图与固定尺度交会接入 (1.1) 的传递性证明。此中间定理显式使用 `MeasuredSlides`，其中包含对每个假想真排斥子的测度、盘族、Jacobian 与分支换元控制、局部投影及首次接触处的 `Transport`。测度所在的空间和动力系统与原系统一致。

**逻辑范围。** [Scope.lean](OneSided/Scope.lean) 证明，在上述轨道、叶和 (1.1) 条件固定后，`Nonempty (MeasuredSlides …)` 等价于所选迭代 $g=f^N$ 的传递性。反向蕴含利用传递系统没有真排斥子，因而按排斥子索引的条件为空。[图册构造](OneSided/GraphCriterion.lean) 不调用这一反向蕴含，直接用解析估计证明所需的 `MeasuredSlides` 存在。

### 如何省去谱分解

1. 在非空闭不变且稳定饱和的集合中[选出一个按包含关系极小的集合](OneSided/MinimalSaturated.lean) $K$。紧性和反向收缩给出局部稳定轨道的[一致正向收敛](OneSided/CoreDecay.lean)。
2. 固定 $p\in K$。记 $L_p$ 为满足以下条件的点 $x$ 的全体。任给 $x$ 和 $p$ 的邻域，都有任意长的 $K$ 内轨道段从前者出发到达后者。该集合含有 $p$ 的反向聚点，闭且不变。若 $y$ 与 $x$ 正向渐近，选取足够大的中间时刻，让现有轨道段与 $y$ 的轨道在该时刻局部交会。反向收缩保证新起点接近 $y$，剩余时间足够长时一致正向收敛保证新终点接近 $p$。稳定饱和性保证新轨道仍在 $K$ 中。因此 $L_p$ 稳定饱和，由极小性得到 $L_p=K$，即[任意晚的相对访问](OneSided/LateVisits.lean)。
3. 局部交会还给出 $K$ 的[严格反向捕获邻域](OneSided/CoreTrap.lean)。若 $K$ 是真子集，便得到体积论证所需的真排斥集。否则上一步已经给出传递性。[Source.lean](OneSided/Source.lean) 证明了这一二择一结论。
4. [几何排除定理](OneSided/LeafCore.lean) 在 (1.1) 下排除真排斥集。由 $g$ 的传递性得到 $f$ 的传递性。

### 另一条使用循环分解的证明

[Subexponential.lean](OneSided/Subexponential.lean) 保留了以 `GeometricInputs` 为条件的 `mixing_of_eq11` 和 `transitive_of_eq11`。这一版本指定维数至少为二，给定某个正次迭代的[循环分解](OneSided/Spectral.lean)及叶几何。[混合性测试](CheckEq11.lean) 检查对所有充分大的时间均有命中的结论。

## 如何使用式 (1.1)

| 数学结论 | Lean 定理 |
|---|---|
| 固定时间上确界的极限条件等价于截至该时刻的最大畸变次指数增长。 | `Cocycle.equation11_iff` |
| 对每个 $\varepsilon>0$，只需找到一个对所有基点同时有效的长度 $n>0$，使 $\log K_s(n)<\varepsilon n$。 | `Cocycle.equation11_iff_good_lengths` |
| 可只在某个固定正整数的倍数上检验极限。 | `Cocycle.equation11_iff_multiples` |
| 一致拟共形或一致多项式畸变界都充分。 | `Cocycle.equation11_of_bounded`、`Cocycle.equation11_of_polynomial` |
| [变纤维](OneSided/Fibers.lean)上可直接使用内在条件数。逐点等距坐标精确保留每个时刻的畸变，无需坐标连续或可测。 | `mixing_of_intrinsic_eq11`、`FiberCocycle.framed_Ks`、`mixing_of_fiber_eq11` |
| [条件数一致有界的坐标变化](OneSided/MetricChange.lean)保持 (1.1)，比较只涉及两端的坐标。 | `Cocycle.FrameChange.equation11_iff_of_condition` |
| 对逆映射验证条件即可推出正向混合性。 | `mixing_of_inverse_eq11` |

[Shear.lean](Shear.lean) 验证了一个区别于一致拟共形的例子。在最大范数下，常值剪切映射 $(x,y)\mapsto(x,y+x)$ 的 $n$ 次幂畸变恰为 $(1+n)^2$，无界且满足 (1.1)。该例只涉及线性余循环。

## 几何证明

| 论文部分 | 证明和代码 |
|---|---|
| §3 排斥子 | [Basin](OneSided/Basin.lean) 和 [Plaques](OneSided/Plaques.lean) 证明吸引域开且真、饱和性、反向进入、通往排斥子的非稳定叶以及稳定叶上的首个边界点。[Spectral](OneSided/Spectral.lean) 在可选循环分解版本中从一个源基本集的循环分解得到所需的相对访问性质。 |
| §3 反向体积 | [Volume](OneSided/Volume.lean) 在源端将可数个单射分支分割成不交集，证明面积上界、紧性给出的统一访问时间、体积比较和小盘像不能包含固定半径球的结论。 |
| §4 临界能量 | [Energy](OneSided/Energy.lean) 证明极大分支接触点处的导数比较、临界能量上界、嵌套球均值比较、二进求和与连通集上不交球的能量计数，得到直径估计。 |
| §5 边界估计 | [JacobianDistortion](https://github.com/jiesongzhang/lean4-smooth-dynamics/blob/a7f62edfdee7e7bb3ad503aa006a14873ed0be57/SmoothDynamics/JacobianDistortion.lean)、[Rescale](OneSided/Rescale.lean)、[LocalScale](OneSided/LocalScale.lean)、[Dyadic](OneSided/Dyadic.lean) 和 [Boundary](OneSided/Boundary.lean) 比较同一中心的两个 Jacobian 样本，截断首次越界时间，选取源半径和二进层数，得到一致上界。 |
| §6 延拓 | [Tracks](OneSided/Tracks.lean)、[Growth](OneSided/Growth.lean) 和 [Continuation](OneSided/Continuation.lean) 用中心路径分段控制轨道，消去依赖未知位移的时间，得到任意小正幂的界。 |
| §6 传递性 | [Exclusion](OneSided/Exclusion.lean) 以有限步延拓全部盘，利用捕获邻域的余量推出边界点仍属于吸引域，排除真排斥子。[Spectral](OneSided/Spectral.lean) 利用连通性和有限余数处理混合性。 |

关键估计包含两个相互依赖的量。若 $X$ 为一加所有已定义位移的上确界，$L$ 为路径长度，$D_j$ 为截至时间 $j$ 的畸变上包络，代码证明

$$
X\le 1+C(1+j)^{d+1}D_j^{2d},\qquad
j\le a+b\log(1+L)+c\log X .
$$

对任意 $\varepsilon>0$，通过次指数上界吸收右端的 $X$ 得到 $X\le C_\varepsilon(1+L)^\varepsilon$。常数的选取先于源盘半径和已延拓时间。最终反证直接对捕获邻域中较小的开邻域使用连续性，不需要抽取终点子列。

## 可选的周期点路线

[Detection](OneSided/Detection.lean) 从最小周期返回复谱等模及正指数差的周期检测得到结论。不同周期点的模长可以不同。这里保留了[返回矩阵的幂](OneSided/Gelfand.lean)、[遍历分解](OneSided/PaperLib.lean)与[次可加一致化](OneSided/Periodic.lean)的证明。

[FromSplitting](OneSided/FromSplitting.lean) 进一步证明了 `Cocycle.equation11_of_splitting`。它以正逆生成元可测、共轭余循环的[投影形式双侧 Lyapunov 分解](OneSided/Splitting.lean)、[局部 Hölder 比较](OneSided/Comparison.lean)、轨道核收缩、周期伪轨跟踪及最小周期谱条件为输入，直接得到 (1.1)。固定坐标中的[正向 Hölder 界](OneSided/GlobalHolder.lean)可推出所需的可测性与局部比较。

该路线证明[共轭算子范数等于畸变](OneSided/Adjoint.lean)，用[双向次指数控制](OneSided/Tempered.lean)构造[适应范数和正测度回归块](OneSided/Adapted.lean)，再[将锥估计转移到周期轨道](OneSided/ShadowCone.lean)。跟踪轨道的周期性与参考轨道回到同一坐标标签保证首尾坐标一致。这一步只构造所需的周期见证，无需假设 `ConeBlocks` 或全谱周期逼近。外部 Oseledets 定理与本项目可测投影接口之间仍需转换，详见 [SOURCES.md](SOURCES.md)。


## 复现主定理

建议在 Linux 或 WSL 上从项目根目录运行。需要 elan、Git、Python 3、Bash 和 `sha256sum`。Git 检出依赖时请保留 LF 换行，建议为工具链、缓存与编译产物预留约 20 GiB。

使用仓库锁定的 Lean 4.36.0 和依赖清单。首条命令取得依赖。Gromov 工程原用另一版 Lean，需要在依赖的本地副本上应用[兼容修改](compat/README.md)。脚本逐一核对原文件和修改结果的哈希值，允许重复执行。

```bash
lake exe cache get
python3 compat/prepare_gromov.py
python3 compat/prepare_gromov.py --check
lake build
lake env bash replay.sh
```

只核对主定理和 Gromov 时，在准备好依赖后可运行

```bash
lake build OneSided.ExplicitClassification
lake env lean -DwarningAsError=true CheckTheoremA.lean
lake env lean -DwarningAsError=true CheckGromov.lean
```

[ProofFootprint.lean](ProofFootprint.lean) 从编译结果追踪证明体。含代数重数的流形版本触及 Mathlib 基线外的 552 个模块，其中 62 个来自 Gromov 工程。混合性与基本群增长上界、局部正则性两条证明均未用到 Gromov。

完成构建后，`lake env bash replay.sh --main` 先核对主定理的几种陈述、群论接口、四维例子和证明依赖。[独立公理检查](BoundaryAudit.lean) 从私有声明的类型和完整证明体追踪到基础环境，记录同名重复生成的定理并核对证明项。见[检查结果](verification/boundary.log)。

完整复验包括上述检查、所有 `Check*.lean`、剪切矩阵计算、[公开声明的公理审计](Audit.lean) 和[含私有声明的证明依赖检查](RawAudit.lean)。也可分别执行 `lake env bash replay.sh --tests` 与 `lake env bash replay.sh --kernel`。[ReplayClosure.lean](ReplayClosure.lean) 以 Mathlib 和其依赖为信任起点，按依赖顺序用 Lean 内核重查其余模块，读取含私有证明体的文件。它逐项报告内核略去的 unsafe 或 partial 实现，若略去任何定理则报错。

## 来源及许可

原始项目代码沿用 [Apache-2.0](LICENSE)。第三方源码、版本和许可见[依赖清单](SOURCES.md)、[内置模块](Vendor/README.md)、[Gromov 说明](compat/README.md)。[本地验证记录](verification.txt)只对应本次快照。
