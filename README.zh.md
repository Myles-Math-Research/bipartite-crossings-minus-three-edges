# 完全二部图删三条独立边的交叉数

[英文论文](manuscript/paper.pdf) · [Lean 证明](M3.lean) · [复验说明](REPRODUCE.md) · [English](README.md)

左右各有七个点，原来左右之间全部相连。去掉三条没有公共端点的连线，能不能只用 55 个交叉画出来？**最低是 56。** 即使同一对边相交三次只计一次，相交两次完全不计，而且忽略所有共端点边对，下界仍是 56。一幅直线图能达到这个数。

取整数 $r,s\ge2$，从 $K_{2r+1,2s+1}$ 删去三条端点两两不同的边，得图 $G$。普通交叉数、独立奇交叉数和直线交叉数满足

$$
\operatorname{cr}(G)=\operatorname{iocr}(G)=\overline{\operatorname{cr}}(G)=(rs-1)(rs-2).
$$

论文允许简单连续弧，边的内部只有有限个真交叉，无三条边在内部交于同一点。不同边可以反复相交，相邻边也能交叉。普通数逐个交点计数，独立奇数只数相交奇数次的无公共端点无序边对。

## 可以推广到哪些删边

若删 $t\le2r$ 条左端点各不相同的边，右端点允许重复，剩余图的独立奇交叉数至少是

$$
(rs-\lfloor t/2\rfloor)(rs-\lceil t/2\rceil).
$$

当 $t\le\min(r,s)$ 时，比[第 2 页比较的整族线性下界](manuscript/paper.pdf#page=2)的最大值多 $\lfloor t^2/4\rfloor$。一侧只有五个点时，三条独立删边的下界可以直接从 [Nie 的结果](https://github.com/GhoulRabbit/independent-odd-crossing-lemmas/blob/b43fbfb050f53e73157c103ab8425143f417f95b/paper.tex)推出。一般下界有时取不到，例如五对五删四条独立边，公式给 4，已有下界达到 5。

[删两条边的前作](https://github.com/Myles-Math-Research/bipartite-crossings-minus-two-edges/releases/tag/v1.0.0)用未受损的行做插值。多删一条以后，完好行数刚好降到多项式的次数上限。这次的[命题 6](manuscript/paper.pdf#page=5)让受损行也参与。原多项式和测试多项式各补一个方向的零点，两组权重同步少掉一个节点，从而用上 [Schaefer–Štefankovič 推论 4.1](https://arxiv.org/pdf/2611.21516v1#page=6)的矩形情形。

## 把子图的下界加起来能得到 56 吗？

七对七时，第 2 页比较的线性下界最高为 54。即使对每个子图都施加这族不等式，并增加两条删边的约束，仍存在一组总和为 54 的[分数权重](supplement/README.md)。它只说明这些实数线性约束本身不足以推出 56。权重不代表实际画法，也不排除利用奇偶性、整数条件或其他定理的推导。

## Lean 与复验

| 原句 | 实际覆盖 |
| --- | --- |
| [`Plane.deletion`](M3.lean#L2057) | 对所有满足定义的整点折线路线给出一般下界，每对独立边只计一次 |
| [`Plane.exact_main`](M3.lean#L2818)、[`Plane.minima`](M3.lean#L2835) | 任意三条匹配边、两项下界、一幅无退化直线见证及相应最小值 |
| [`Plane.affine_exact`](M3.lean#L3125) | 以任意线性有序域中的开线段实际交点计数，端点仍是整数坐标 |
| [`detector`](M3.lean#L848)、[`recover`](M3.lean#L1208) | 带给定零点的局部微分复证、逐行恢复 |

上表各声明均在 `M3` 中。[复验说明](REPRODUCE.md)列出固定题面和逐条量词对照。连续画法到整点折线的过渡见[论文第 11 页](manuscript/paper.pdf#page=11)，双盘构造和具体数值尺度也在 Lean 范围外。

进入已准备好的 Lean 4.33.1 与对应 Mathlib 环境运行 `bash verify.sh`。另用 `python3 -B check.py` 检查小规模算例，用 `python3 -B check.py 3 3` 输出七对七的整数坐标。详细条件与论文重编见[复验说明](REPRODUCE.md)。

本稿为独立预印本，未经同行评议，未声明首创。OpenAI Codex 参与研究、形式化、检查和写作。原创程序与 Lean 源码按 [MIT](LICENSE) 许可，原创文字和图表按 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 许可。详见[归属及第三方条款](THIRD_PARTY.md)。
