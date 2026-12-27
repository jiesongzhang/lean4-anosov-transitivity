# 单侧次指数畸变与 Anosov 传递性

[English](README.md) · [独立测试](CheckEq11.lean) · [外部定理与源码清单](SOURCES.md) · [公理审计](Audit.lean) · [构建记录](verification.txt)

本仓库形式化了 *One-sided periodic data and the classification of Anosov diffeomorphisms* 中从式 (1.1) 经第 3–6 节得到拓扑混合与拓扑传递的论证。**目前的 Lean 结论以谱分解和叶几何为条件。** 从光滑 Anosov 定义构造这些输入仍待完成。后续分类部分不在本仓库的范围内。

## 主定理

设 $f$ 是紧连通度量空间上的同胚，$A$ 为可逆实线性余循环，各时刻的畸变函数连续。目标应用取 $A_n(x)=Df_x^n|_{E^s_x}$，假设

$$
K_s(n)=\sup_{x\in M}\bigl(\lVert A_n(x)\rVert\,\lVert A_n(x)^{-1}\rVert\bigr),
\qquad \lim_{n\to\infty}\frac{\log K_s(n)}{n}=0. \tag{1.1}
$$

两项范数取自同一条长度恰为 $n$ 的轨道段。另一方向不加指数条件。

[Subexponential.lean](OneSided/Subexponential.lean) 的 **`mixing_of_eq11`** 和 **`transitive_of_eq11`** 从 (1.1) 与 `GeometricInputs` 推出原映射的拓扑混合与传递性。几何输入指定纤维维数至少为二，并给出某个正次迭代 $f^N$ 的[源基本集循环分解](OneSided/Spectral.lean)与[叶几何](OneSided/GeometricCore.lean)。其中用到的畸变界是 $D_j=\max_{0\le i\le Nj}K_s(i)$。Lean 先从 (1.1) 证明 $D_j$ 次指数增长，再排除真排斥子，最后利用连通性和循环分解得到原映射的混合性。排除真排斥子的定理 `no_repeller_of_eq11` 单独成立，无需谱分解。

```lean
import OneSided.Subexponential
open OneSided

#check mixing_of_eq11
#check transitive_of_eq11
#check open_sets_of_eq11
#print axioms mixing_of_eq11
```

[独立测试](CheckEq11.lean) 将 (1.1) 和对任意两个非空开集、任意充分大的时间均有命中的结论完全展开，并检查没有导入周期点路线、PaperLib 或 TauCeti。这一证明不需要 Kalinin、Wang–Sun、Oseledets、遍历分解或周期跟踪。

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

## 可选的周期点路线

[Detection](OneSided/Detection.lean) 从最小周期返回复谱等模及正指数差的周期检测得到结论。不同周期点的模长可以不同。这里保留了[返回矩阵的幂](OneSided/Gelfand.lean)、[遍历分解](OneSided/PaperLib.lean)与[次可加一致化](OneSided/Periodic.lean)的证明。

[FromSplitting](OneSided/FromSplitting.lean) 进一步证明了 `Cocycle.equation11_of_splitting`。它以正逆生成元可测、共轭余循环的[投影形式双侧 Lyapunov 分解](OneSided/Splitting.lean)、[局部 Hölder 比较](OneSided/Comparison.lean)、轨道核收缩、周期伪轨跟踪及最小周期谱条件为输入，直接得到 (1.1)。固定坐标中的[正向 Hölder 界](OneSided/GlobalHolder.lean)可推出所需的可测性与局部比较。

该路线证明[共轭算子范数等于畸变](OneSided/Adjoint.lean)，用[双向次指数控制](OneSided/Tempered.lean)构造[适应范数和正测度回归块](OneSided/Adapted.lean)，再[将锥估计转移到周期轨道](OneSided/ShadowCone.lean)。跟踪轨道的周期性与参考轨道回到同一坐标标签保证首尾坐标一致。这一步只构造所需的周期见证，无需假设 `ConeBlocks` 或全谱周期逼近。外部 Oseledets 定理与本项目可测投影接口之间仍需转换，详见 [SOURCES.md](SOURCES.md)。

## 从光滑系统到主定理还缺什么

| 输入 | 待验证的数学内容 |
|---|---|
| 稳定导数 | 在实际稳定丛上构造导数作用，并验证每个固定长度的畸变函数连续。 |
| 谱分解 | 源基本集的反向捕获邻域、循环分解与一个循环块上返回映射的相对混合性。 |
| 叶几何 | 固有叶度量的紧球与极小线段、括号映射、局部滑动族、短步延拓和轨道控制。 |
| 几何分析 | 叶体积与 Jacobian 的坐标实现、截断函数的分支及导数控制、局部倍增和弱 Poincaré 不等式。 |

## 复现

仅检查 (1.1) 路线，使用仓库锁定的 Lean 4.36.0 与依赖，在根目录执行

```sh
lake exe cache get
lake build OneSided.Subexponential
lake env lean -DwarningAsError=true CheckEq11.lean
lake env lean -DwarningAsError=true Shear.lean
```

完整构建、公理审计和内核复核可用以下命令

```sh
(cd Vendor && sha256sum -c SHA256SUMS)
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env bash replay.sh --vendor
```

[Audit.lean](Audit.lean) 检查全部本地模块及共享 Jacobian 模块的声明与公理依赖，并分别遍历直接证明和各条周期点路线的证明项。`leanchecker` 逐模块复核，选项 `--vendor` 也会检查随仓库提供的外部模块。公理审计不会自动验证光滑实现的假设。

许可为 [Apache-2.0](LICENSE)。[Vendor](Vendor/README.md) 记录了所用外部源文件的许可、版本和校验值。
