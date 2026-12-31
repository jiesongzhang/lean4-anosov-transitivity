# 定理 A 的证明与核对指南

2026 年 12 月 31 日　｜　Lean 4.36.0　｜　*On Anosov diffeomorphisms with subexponential distortion*

对应文稿为 `One_Sided_Subexponential_Distortion.tex`，SHA-256 为 `573e9bfb9f19ea746402b4f6a07c0438bae2864567af07f6495566b433e48c86`。

## 一份只使用 Mathlib 语言的陈述

[ManifoldStatement.lean](OneSided/ManifoldStatement.lean) 只导入 Mathlib。它把 $C^2$ 微分同胚、子空间、不变性、范数界、维数和式 (1.1) 放在同一命题中。无需指定底空间距离或稳定限制的线性同构。取第二个导数范数的地方恰好是 $f^n x$，具体见 [正反范数等式](OneSided/DirectDistortion.lean)。[manifoldTheorem](OneSided/ManifoldClassification.lean) 先由紧致性和图册得到第二可数性，再取相容距离，最后证明该命题。

此处用满覆盖 $p$ 给出轨道商，纤维相等当且仅当两个点在同一轨道。由于 $p$ 是商映射，这一陈述直接识别出商空间。另一个版本显式构造轨道商上的同胚。两个版本都使用原映射。命题的形式可在 [CheckManifold.lean](CheckManifold.lean) 核对。

[CheckClassical.lean](CheckClassical.lean) 从更常用的双向时间估计出发，在 $E^s$ 上用 $Df^n$、在 $E^u$ 上用 $Df^{-n}$ 的收缩，稳定秩下界只在一个点给定。把不稳定向量先送到 $f^n x$ 再应用反向估计，由链式法则得到主入口的正向下界。子丛秩在连通流形上不变。结论还显式写出每个基点的基本群有限生成，且任意有限生成集的字球上下界均可取次数 $m=\dim M$。

## 进一步复核的三处入口

1. [CheckTheoremA.lean](CheckTheoremA.lean) 的 `manuscriptStatement` 单独写出假设与结论。这里能核对导数作用的方向、范数、上确界、时间一共轭和矩阵谱。
2. [ClosedClassification.lean](OneSided/ClosedClassification.lean) 的 `AnosovSplitting.theoremA` 是供其他证明调用的短入口。[ExplicitClassification.lean](OneSided/ExplicitClassification.lean) 将有限群、作用、矩阵、同胚和覆盖映射逐一写成存在量词。
3. [CheckJordanIntegration.lean](CheckJordanIntegration.lean) 将该入口用于可具体计算的四维环面。可在 [CheckJordan.lean](CheckJordan.lean) 核对导数限制、稳定秩和非一致拟共形性。

## 上一版本的三个前提

此前 [StatementA](OneSided/StatementA.lean) 的主入口改名为 `theoremA_of_inputs`。它仍可用作单独的条件定理。下表各行都已有证明。

| 前提 | 新证明 | 如何核对 |
|---|---|---|
| `HasLocalCharts` | [光滑局部加法](OneSided/LocalAddition.lean)、[从双曲分解取得标架](OneSided/BundleHolder.lean)、[变换度量](OneSided/BundleMetric.lean) | [局部坐标](CheckLocalAddition.lean)、[两个方向的标架](CheckBundleHolder.lean) |
| `GrowthTheorem` | [对接 Gromov 的字球](OneSided/GromovGrowth.lean) | [追踪证明体](RawAudit.lean)、[依赖版本与改动](compat/README.md) |
| `DiscreteRepresentationTheorem` | [有限核表示与实完备化](OneSided/MalcevRep.lean) | [幂零群测试](CheckMalcevRep.lean) |

[RawAudit.lean](RawAudit.lean) 遍历展开版定理所用的证明体，检查上述结果确实在证明链中。[Audit.lean](Audit.lean) 另行检查公开声明的公理依赖。[CheckGromov.lean](CheckGromov.lean) 列出群论接口及其公理。定理的显式参数必须另看其类型。仅凭 `#print axioms` 看不出是否还假设了一个未证命题。

## 哪些证明实际用到了 Gromov 定理

[ProofFootprint.lean](ProofFootprint.lean) 直接读取编译结果的私有证明体，从目标声明递归追踪值中引用的常量。追踪范围是本项目和四组外部源码，遇到 Mathlib 及其基础依赖即停止。该检查和内核重放分开进行。数字包含编译器生成的定理，也不代表最短证明。

| 入口 | 实际触及的模块 | 其中 Gromov 模块 | 定理条目 |
|---|---:|---:|---:|
| `manifoldTheorem`，含特征根的代数重数 | 552 | 62 | 5,421 |
| `AnosovSplitting.theoremA` | 517 | 62 | 5,290 |
| `growthTheorem` | 64 | 62 | 1,409 |
| `AnosovSplitting.stable_dynamics` | 326 | 0 | 2,794 |
| `AnosovSplitting.local_regularity_lemma` | 206 | 0 | 1,328 |

这些行之间有重叠。例如分类定理用到了增长定理。内核重放覆盖整个工程，包括额外推论、对照证明、例子和引入但未直接引用的模块。完整的 [Gromov 检查](RawAudit.lean) 还单独审计导入的全部 71 个上游模块中的定理。

## 核验时的信任范围

- [公理检查](BoundaryAudit.lean) 只导入 Mathlib 和 Lean。它把其余 773 个模块的私有声明表作为数据读取，对 12,827 个安全声明条目的类型和证明或定义逐项取常量依赖。每条引用必须落在同一批安全声明内，或属于基础环境。对跨出这批声明的 11,115 个不同名字调用 Lean 的公理收集器，得到的并集仅为 `propext`、`Classical.choice` 和 `Quot.sound`。详见[结果](verification/boundary.log)。
- [内核重放](ReplayClosure.lean) 用 Lean 重新检查这些声明。9,284 是定理条目数，包含自动生成的条目。内核在同名同类型的定理上会去重。额外检查确认工程内部的 26 个重复条目与原证明项相同，另有 2 个与基础环境同名的自动生成的同余引理（`congr_simp`），已改用新名字单独交给内核重查。
- Lean 重放略过 12 个编译器生成的递归实现，均已[列出](verification/kernel.log)。它们都不是定理，也没有安全声明引用它们。基础环境本身与编译器没有在这里重证。
- 编译完成后可先运行 `lake env bash replay.sh --main` 核对主定理的几种陈述、群论接口、四维例子、上面的公理检查和证明依赖。需要逐模块重放时运行 `lake env bash replay.sh --kernel`。不带参数运行执行完整检查。

## 文稿逐项对照

表中的“所用形式”指 Lean 证明使用了该命题的定量内容或替代陈述。它可能只对证明用到的图册、测试函数或参考盘成立。

| 文稿 | Lean 中核对的位置 | 范围 |
|---|---|---|
| 定理 A | [主入口](OneSided/ClosedClassification.lean)、[展开检查](CheckTheoremA.lean) | 论文假设及结论，另给出稳定谱等模、环面有限覆盖和整数矩阵 |
| 例 1.1 | [Jordan](OneSided/Jordan.lean)、[实例](CheckJordanIntegration.lean) | 对标准平坦度量给出精确公式与二次增长极限，在环面的实际微分上验证 |
| 引理 2.1 | [局部正则性](OneSided/UnstableRegularLemma.lean)、[浸入坐标](OneSided/UnstableRegularOriginal.lean)、[面积控制](OneSided/HausdorffArea.lean) | 给出不稳定丛的局部 $C^1$ 标架、归一化叶坐标中的短程滑移及其逆、绝对 Jacobian 的一致极限 |
| 引理 3.1 | [反向体积比较](OneSided/Volume.lean) 的 `comparison` | 先选有限个参考盘，证明与允许的单位球之间最终成立的一致比较。保留依赖于盘与球的起始时间 |
| 命题 3.2 | [禁止覆盖](OneSided/Volume.lean) 的 `forbidden`、[混合后的版本](OneSided/ProductCoverHoles.lean) | 按小尺度与目标球组织，够用于排除真排斥子及全局延拓 |
| 引理 4.1 | [临界能量](OneSided/Energy.lean)、[圆盘估计](OneSided/ProductCoverAnalysis.lean) | 将能量、球均值与直径关系拆开，针对证明中的局部映射验证所需假设 |
| 命题 5.1 | [边界估计](OneSided/Boundary.lean) 的 `diameter` | 在滑移的距离函数上得到 $K(1+j)^{d+1}D_j^{2d}$ |
| 命题 6.1 | [路径输运](OneSided/PathTransport.lean)、[同一图册与覆盖](OneSided/ManuscriptGeometry.lean) | 全局结论覆盖可求长路径，排斥盆内的延拓另用于反证 |
| 引理 7.1 | [路径无关性](OneSided/PathIndependence.lean)、[单连通性](OneSided/ProductCoverSimplyConnected.lean)、[覆盖](OneSided/ProductCover.lean) | 在两方向的叶内乘积上构造覆盖，给出单连通性以及乘积交点 |
| 命题 7.2 | [多项式估计](OneSided/ProductCover.lean) 的 `Total.polynomial_original` | 覆盖的距离与沿两条叶段的距离之和作比较，再转成字球估计 |
| 引理 8.1 | [模型平均与平移](OneSided/ModelSpectrum.lean) 的 `translation_bound_of_local` | 从局部平移费用推出全局估计，结合能量比较使用 |
| 命题 8.2 | [谱比较](OneSided/VectorModelClassification.lean)、[整数矩阵](OneSided/LiftSpectrum.lean) | 在模型上先得到稳定模相等，最终表述为同一个整可逆矩阵的复特征多项式根条件 |

## 和论文本身的对应

给定紧致无边界的连通光滑流形，切丛赋连续黎曼度量，基空间的距离可取任意相容距离。再给定$C^2$ 的 $f$ 及逆、[切空间 Anosov 分解](OneSided/AnosovSplitting.lean)、每点稳定秩至少为 2，以及

$$
\lim_{n\to\infty}\frac{1}{n}\log\sup_{x\in M}
\left(\left\|Df^n_x|_{E_x^s}\right\|
       \left\|(Df^n_x|_{E_x^s})^{-1}\right\|\right)=0.
$$

[StableRestriction](OneSided/StableRestriction.lean) 取同一基点、同一轨道段的导数限制和逆。稳定空间以正向导数趋于零刻画，`AnosovSplitting.stable_eq` 证明它等于给定分解的稳定子空间。另一方向没有附加畸变或周期指数条件。正稳定秩已足以推出空间非平凡。论文中的秩下界由最终入口保留，部分中间结果可用更弱的条件。

取 $m=\dim M$。[TorusClassification](OneSided/TorusClassification.lean) 给出有限群 $\Delta$ 在 $\mathbb T^m=(\mathbb R/\mathbb Z)^m$ 上的自由仿射作用、双向保持整数格的实线性同构 $L$、其诱导的环面映射 $A$、商映射 $\bar A$ 及同胚 $h$。在全部点上有

$$
h\circ f=\bar A\circ h,\qquad p\circ A=f\circ p,
\qquad p=h^{-1}\circ q,
$$

其中 $q$ 是轨道商投影。[TorusProjection](OneSided/TorusProjection.lean) 验证 $p$ 满射且为覆盖，每根纤维与 $\Delta$ 等势，并给出 $A$ 的连续加法群自同构结构。$L$ 的复特征值满足 $|z|=r$ 或 $|z|>1$，其中 $0<r<1$。[RealHyperbolic](OneSided/RealHyperbolic.lean) 将复特征向量方程写成实部与虚部的两个方程。[维数核对](OneSided/SpectrumBridgeTorusDimension.lean) 独立证明环面维数与流形模型空间维数相同。结论针对时间一的 $f$。

## 几何输入是如何构造的

**度量。** 两个连续黎曼度量在紧流形上一致可比。若比较常数为 $K$，同一段轨道的两个方向的算子范数各损失至多 $K^2$，故畸变最多损失 $K^4$。取对数除以 $n$ 后误差趋零。见 [BundleMetricRate](OneSided/BundleMetricRate.lean)。形式化在证明中选择光滑辅助度量和相应的路径距离，保留原拓扑、光滑结构、映射和分解。最终分类无需把输入的相容距离额外指定成黎曼距离。

**局部乘积。** 局部加法用单位分解拼出公共对数，再在零截面附近做参数化求逆。两个方向的标架来自图变换估计，局部正交归一化保留各轴的度量。这里允许稳定丛非平凡，也无须两丛彼此正交。核心入口是 [localCharts](OneSided/BundleHolder.lean)。[分块序列方程](OneSided/CrossSequence.lean)用一致压缩构造局部图、跟踪和局部乘积。

**引理 2.1。** 在配备相应黎曼距离和 $C^1$ 黎曼度量的情形，[局部正则性检查](CheckUnstableRegular.lean) 给出实际切丛上的不稳定方向 $C^1$ 标架及局部平凡化。沿短不稳定段在稳定叶间作滑移，以中心归一化的叶坐标计算，局部映射和逆都是 $C^1$，相应导数范数有统一上界 2，绝对 Jacobian 一致趋于 1。[浸入检查](CheckUnstableImmersion.lean) 证明叶图到环境流形的导数在每点是到相应稳定子空间的线性同构，中心处为等距同构。该局部结论有单独的形式化入口，分类只依赖其中所需的定量内容。

**路径估计。** [transport_and_product](OneSided/ManuscriptGeometry.lean) 的长度版本使用给定的黎曼距离和 $C^1$ 黎曼度量。它给出统一的稳定闭盘半径 $a>0$。对每个 $\varepsilon>0$ 选定同一个常数 $K_\varepsilon$，对每条从盘心出发的可求长不稳定路径 $\beta$、全部时间和盘上所有点有

$$
d_s(H_{\beta|[0,t]}z,\beta(t))\le
 K_\varepsilon(1+\ell(\beta))^\varepsilon.
$$

因此直径至多为右侧的两倍。路径长度采用环境距离的总变差，叶距由叶内路径的变差取下确界。证明还在同一提升空间上给出 $d\le d_u+d_s\le C(1+d)^q$，中间的两段经过全局乘积交点。这里选用正迭代构造图册，稳定集与不稳定集均对应原映射。

## 进入幂零群论以前

**基本群多项式增长。** [ProductCoverAnosov](OneSided/ProductCoverAnosov.lean) 从图册和式 (1.1) 得到某个正迭代的定量乘积条件。[ProductCoverTransfer](OneSided/ProductCoverTransfer.lean) 给出更换万有覆盖时的转移。[FiberCounting](OneSided/FiberCounting.lean) 用乘积坐标区分同一纤维中的点。叶段长度的多项式控制与指数收缩把所需编码窗口压到对数长度。[WordGrowth](OneSided/WordGrowth.lean) 将计数界转成字球基数界。对每个基点和每个有限字母表 $S$，存在 $C>0$ 使 $|B_S(n)|\le C(1+n)^d$，次数 $d$ 可同时选取。[FundamentalGrowth](OneSided/FundamentalGrowth.lean) 还给出有限生成性。

**环面模型的充要条件。** 用前述度量替换和局部图构造取得路径度量与局部图后，对每个 $x\in M$，[classification_criterion](OneSided/PaperClassification.lean) 证明

$$
\text{存在上述环面模型}\quad\Longleftrightarrow\quad
\pi_1(M,x)\text{ 含有限指数交换子群}.
$$

正向实际得到正规子群 $B\simeq\mathbb Z^m$ 及 $\pi_1(M,x)/B\simeq\Delta$，见 [SpectrumBridgeTorusGroup](OneSided/SpectrumBridgeTorusGroup.lean)。反向从任意有限指数交换子群中取得特征自由交换子群，在实向量空间上显式构造格子，然后得到共轭与谱结论。原先给定的子群可以有挠，也无需正规。

**两个系统之间的分类。** [两个系统的分类入口](OneSided/MarkedClassification.lean)从光滑动力学假设和各自的式 (1.1) 出发，两个系统都有不动点。拓扑共轭等价于选取不动点后两基本群诱导作用同构。预先固定两个不动点，则无标记共轭的判据允许诱导作用相差一个内自同构。若指定同构 $i$ 严格交织诱导作用，则恰有一个共轭 $T$ 同时满足 $T(x)=y$ 和 $T_*=i$。唯一性只针对带这些标记的共轭。这里使用 Mathlib 的 `FundamentalGroup.mapOfEq`。

## 从字球到格子

**Gromov。** [WordGrowth](OneSided/WordGrowth.lean) 的字球是 $(\{1\}\cup S\cup S^{-1})^n$。[GromovGrowth](OneSided/GromovGrowth.lean) 证明这恰好等于上游的 `CayleyBall S n`。对 $n\ge1$，用 $C(1+n)^d\le C2^d n^d$ 把常数换成 $C2^d$。有限生成性给出所需的有限生成集。由此能直接调用 Aaron Hill 的 `FormalConjecturesCheck.gromov_forward`，取得有限指数幂零子群。这里使用正向蕴含。Google 的同名猜想陈述可供对照，OpenAI Math 引用的也是 Hill 的证明。

**Malcev。** 任意有限生成幂零群的子群都有限生成，此处复用 [OAI](Vendor/README.md) 的相关证明。[挠元处理](OneSided/NilTorsion.lean)先取有限正规挠群的商。[中心循环归纳](OneSided/NilCyclic.lean)把无挠商拆成逐层的整数坐标。三角乘法的整数多项式恒等式在实坐标上延拓，再用多项式幂映射构造指数坐标。整数格点给出离散像。参见 [MalcevRep](OneSided/MalcevRep.lean)。另有[同态的唯一连续延拓](OneSided/MalcevRepUniversal.lean)和[秩的可加性及有限指数不变性](OneSided/MalcevRepHirsch.lean)。

## 从增长到仿射模型的两种实现

论文第 7 节末引用 Hammerlindl 的判据。这里改用基本群和轨道匹配。由虚幂零性取得特征有限指数幂零子群。离散表示的余紧性由[连通包络](OneSided/VectorModelCompletion.lean)得到。有限核中元素的轨道有限，提升的周期共轭类障碍迫使核平凡。格子自同构的[延拓存在性](OneSided/VectorModelGraph.lean)与[唯一性](OneSided/VectorModelLatticeUnique.lean)都已证明。

- [ClassificationReduction](OneSided/ClassificationReduction.lean) 先构造整个覆叠群的仿射作用，处理有限阶元素和正规化条件，再证明提升自动双曲并得到商上的共轭。
- [DirectClassification](OneSided/DirectClassification.lean) 先对有限指数平移格子匹配双向轨道，再用有限多个陪集给出的紧性控制，迫使其余覆叠变换的位移振荡消失，从而将它们实现为仿射变换。

两种实现共享局部几何、轨道匹配和谱比较。第二种实现对第一种的偏移量构造没有依赖，这一项由 [RawAudit.lean](RawAudit.lean) 检验。

## 第 8 节的最后步骤

[VectorModelClassification](OneSided/VectorModelClassification.lean) 构造模型的收缩子群、体积和内在几何，证明稳定维数匹配，再用能量比较控制复化作用的稳定谱。此处不假设拓扑共轭可微。[AbelianModel](OneSided/AbelianModel.lean) 用广义特征空间的括号关系、逆向收缩和离散格子排除非零导代数。[AffineClassification](OneSided/AffineClassification.lean) 通过平移子群和剩余有限群得到标准环面商。

**代数重数。** [RootCount](OneSided/RootCount.lean) 用提升唯一性核对任何实现同一环面映射的整数矩阵。[RootCountSpectrum](OneSided/RootCountSpectrum.lean) 对正向和反向趋零的互补子空间分解特征多项式，允许非实根与 Jordan 块。于是单位圆内外复根按代数重数计的个数分别为 $\dim E^s_x$ 和 $\dim E^u_x$，对每个 $x$ 成立。见 [CheckRootCount.lean](CheckRootCount.lean)。

## 基本群的精确增长次数

分类之前只使用存在某个多项式上界。得到模型后，每个基点 $x$ 的基本群含有限指数正规子群 $B\simeq\mathbb Z^m$，其中 $m=\dim M$。[LatticeGrowth](OneSided/LatticeGrowth.lean) 将任意字分解成一个陪集和 $m$ 个整坐标。每加一个字母，每个坐标的变化落在一个固定有限集里，因而有次数 $m$ 的上界。反向计数时取 $\{0,1\}^m$ 的像作字母表，长度为 $n$ 的字能到达 $\{0,\ldots,n\}^m$ 的全部格点。[SharpWordGrowth](OneSided/SharpWordGrowth.lean) 把这些字母写成任意有限生成集下的有界长度字，从而得到下界。

[ExactDegree](OneSided/ExactDegree.lean) 推出对任意有限生成集 $S$ 都有 $c(1+n)^m\le |B_S(n)|\le C(1+n)^m$，常数可依赖于 $S$ 和基点。在工程的定义下，`PolynomialGrowth (FundamentalGroup M x) k` 与 $m\le k$ 等价。该结论在分类之后证明，未用于 Gromov 定理的前提。

## 例子、推广与限制

**四维环面。** 取 $C\in SL(2,\mathbb Z)$ 具有特征值 $0<\lambda<1<\lambda^{-1}$。取标准平坦黎曼度量，按文稿构造对角块为 $C$、右上块为单位阵的四维自同构。[JordanRealization](OneSided/JordanRealization.lean) 在实际切空间上算出稳定限制，[JordanExact](OneSided/JordanExact.lean) 和 [JordanDistortion](OneSided/JordanDistortion.lean) 给出

$$
 K_s(n)=\left(\frac{\sqrt{(n/\lambda)^2+4}+n/\lambda}{2}\right)^2,
 \qquad \frac{K_s(n)}{n^2}\longrightarrow\lambda^{-2}.
$$

因此稳定畸变无界，但满足式 (1.1)。具体取 $C=\left(\begin{smallmatrix}2&1\\1&1\end{smallmatrix}\right)$ 得 $\lambda=(3-\sqrt5)/2$。这项测试同时检查了假设可满足性和对主定理的实际调用。

**较低正则性。** [HolderClassification](OneSided/HolderClassification.lean) 允许 $C^1$ 映射的导数在局部坐标中 Hölder 连续，逆映射先假设可微。见 [COneHolder](OneSided/BundleHolderAlphaChart.lean) 的逐图定义和 [逆映射证明](CheckBundleHolderAlpha.lean)。在非平凡流形上可去掉稳定秩下界。每个 $x$ 和每个 $\varepsilon>0$ 只需存在一个正整数 $n$，使 $K_s(n,x)\le e^{\varepsilon n}$。也可使用逐点下极限为零。见 [HolderLengthCriterion](OneSided/HolderLengthCriterion.lean)。

**余维一。** [BundleHolderLine](OneSided/BundleHolderLine.lean) 只需在一点知道某一方向维数为一。模型中该方向的维数由共轭和稳定集的拓扑维数确定。有限仿射作用的线性部保持整格子，有有限阶，与提升的某正幂交换。自由作用排除了无不动向量的非平凡线性部。[线性部的证明](OneSided/BundleHolderLineHolonomy.lean) 将一个非零整不动向量投影到稳定线。反向有界子空间不含非零格点，故该投影非零，线性部在稳定线上恒等。每个格点与其像之差又是反向有界的格点，只能为零。于是有限作用全为平移。[TranslationQuotient](OneSided/TranslationQuotient.lean) 换格子后直接得到标准环面。逆映射给出另一方向的结论。这里没有加入畸变率假设。[FranksNewhouse](OneSided/FranksNewhouse.lean) 的入口还给出任一方向的余维一结论，以及非平凡且维数至多三时的结论。

**范围。** 完成定理 A 的形式证明与逐条翻译文稿属于不同目标。文稿使用的谱分解、排斥盆边界体积比较、若干局部正则性与整体分类的引用，Lean 中有些通过局部图、测度比较、轨道匹配或其他独立论证绕开。可选的周期指数判据另有假设，不在本定理的证明链中。上述结果也未去掉一般高维情形的单侧畸变条件。

复验命令见 [README.zh.md](README.zh.md)，本次记录见 [verification.txt](verification.txt)。
