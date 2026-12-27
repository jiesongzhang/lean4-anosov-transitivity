# 单侧周期谱与 Anosov 传递性

[English](README.md) · [外部定理与源码清单](SOURCES.md) · [公理审计](Audit.lean) · [构建记录](verification.txt)

这里形式化的是 *One-sided periodic data and the classification of Anosov diffeomorphisms* 第 2–6 节中从单侧周期谱到拓扑混合、拓扑传递的论证。**目前得到的是条件定理。** 具体光滑 Anosov 系统的几何与余循环输入仍需构造。后续分类部分不在本仓库的范围内。

## 主入口

设 $f$ 是紧连通度量空间上的同胚，$C$ 为可逆实线性余循环，每个有限段的畸变函数都连续。目标应用取稳定导数，几何输入要求纤维维数至少为二。记 $A_n(x)$ 为余循环乘积，$K(A)=\lVert A\rVert\lVert A^{-1}\rVert$。

[Detection.lean](OneSided/Detection.lean) 中的 `mixing_of_detection` 与 `transitive_of_detection` 在以下条件下证明原映射拓扑混合，从而拓扑传递。

1. 每个周期点的最小周期返回算子都有满足 `ComplexReturn` 的复化，其复谱等模。不同周期轨道的模长可以不同。
2. 若某个遍历概率测度下 $n^{-1}\log K(A_n(x))$ 几乎处处收敛到正数，则存在一个周期点 $p$ 和正返回时间 $k$，使得 $\lim_{m\to\infty}(km)^{-1}\log K(A_{km}(p))>0$。
3. 某个正次迭代满足 [GeometricInputs](OneSided/Main.lean) 中的谱分解与叶几何条件。

第 2 项只要求检出正指数差。一圈的条件数大于一无法替代返回算子各次幂的渐近增长。若已经知道周期逼近，可直接用 [PaperLib.lean](OneSided/PaperLib.lean) 的 `transitive_of_periodic_approximation`。

## 这一轮接入了什么

- **遍历分解已接入主证明。** 用 PaperLib 的 Kingman 极限定理和遍历分解核，证明几乎处处的极限与相应遍历分量上的常数相等。这一步可以直接处理次可加的对数畸变。
- **周期逼近有一条更弱的替代路线。** [Closing](OneSided/Closing.lean) 从周期伪轨跟踪及双向收缩得到指数跟踪。[RegularReturns](OneSided/RegularReturns.lean) 在正测度集合内找任意晚的近回归。[Cone](OneSided/Cone.lean) 对 $X\mapsto AXA^{-1}$ 验证有限步锥估计可以推出正周期指数差。产生这种锥估计的正测度集合仍是 `Cocycle.ConeBlocks` 假设。
- **局部乘积结构已归约到固定尺度。** [Bracket](OneSided/Bracket.lean) 从轨道括号、收缩和局部有界的叶内提升，证明任意小叶内半径下的两种交点都存在。具体流形上这些输入仍需验证。
- **测地线段的估计已经证明。** [Radial](OneSided/Radial.lean)、[Lifting](OneSided/Lifting.lean)、[Patch](OneSided/Patch.lean) 和 [Geometry](OneSided/Geometry.lean) 依次处理到吸引域补集的距离、闭球提升、三段导数的链式法则和连通弧上的乘积盒估计。原先作为假设的 `Transport.segments` 已成为主证明用到的定理。
- **分支换元有了坐标版本。** [ChangeOfVariables](OneSided/ChangeOfVariables.lean) 用逆函数定理、Lindelöf 性质和 Mathlib 的积分换元公式，允许源与目标有不同的体积密度。这个构造可用于验证体积输入，相应的叶坐标仍需提供。

## 已在 Lean 中证明的内容

| 论文部分 | 证明和代码 |
|---|---|
| §2 周期数据 | [Cocycle](OneSided/Cocycle.lean) 构造实际算子乘积及其条件数上包络。[LeastPeriod](OneSided/LeastPeriod.lean) 从最小周期转到任意正返回时间。[Gelfand](OneSided/Gelfand.lean) 对复化返回及其逆使用 Gelfand 公式，允许 Jordan 块。 |
| §2 一致化 | [Periodic](OneSided/Periodic.lean) 对不同初始点和不同长度的经验测度取聚点，证明不变性，求和所有偏移的次可加分块估计，通过支配收敛排除正增长。 |
| §3 排斥子 | [Basin](OneSided/Basin.lean) 和 [Plaques](OneSided/Plaques.lean) 证明吸引域开且真、饱和性、反向进入、通往排斥子的非稳定叶以及稳定叶上的首个边界点。[Spectral](OneSided/Spectral.lean) 从一个源基本集的循环分解得到所需的相对访问性质。 |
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

## 从光滑系统到定理入口还缺什么

| 输入 | 待验证的数学内容 |
|---|---|
| 稳定导数 | 等距标架中的余循环、有限段条件数的连续性，以及周期谱和复化数据的对应。 |
| 周期指数 | 从 Wang–Sun 或 Kalinin 型结论得到正指数差的周期检测，或从 Oseledets 分解、适应范数及 Hölder 控制构造上述锥估计。 |
| 谱分解 | 源基本集的反向捕获邻域、循环分解与一个循环块上返回映射的相对混合性。 |
| 叶几何 | 固有叶度量的紧球与极小线段、括号映射、局部滑动族、短步延拓和轨道控制。 |
| 几何分析 | 叶体积与 Jacobian 的坐标实现、截断函数的分支及导数控制、局部倍增和弱 Poincaré 不等式。 |

## 复现

使用仓库锁定的 Lean 4.36.0、Mathlib 和公共库提交，在根目录执行

```sh
(cd Vendor && sha256sum -c SHA256SUMS)
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env bash replay.sh --vendor
```

[Audit.lean](Audit.lean) 展开非空开集的传递性结论，检查声明的公理依赖，同时遍历主证明项以确认关键引理确实被调用。`leanchecker` 逐模块复核，选项 `--vendor` 也会检查随仓库提供的外部模块。公理审计不会自动验证光滑实现的假设。

许可为 [Apache-2.0](LICENSE)。[Vendor](Vendor/README.md) 记录了所用外部源文件的许可、版本和校验值。
