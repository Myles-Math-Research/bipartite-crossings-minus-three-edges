# Crossing numbers after three independent deletions in an odd-by-odd complete bipartite graph

[Paper (PDF)](manuscript/paper.pdf) · [Lean proof](M3.lean) · [Verification](REPRODUCE.md) · [中文](README.zh.md)

Can 55 crossings suffice if three disjoint connections are removed from a complete seven-by-seven bipartite graph? **Every drawing still has at least 56 independent pairs of edges crossing oddly.** A straight drawing has exactly 56 crossings.

For integers $r,s\ge 2$, let $M$ be any three edges with six different endpoints in $K_{2r+1,2s+1}$. Put $G=K_{2r+1,2s+1}-M$. Then

$$
\operatorname{iocr}(G)=\operatorname{cr}(G)=\overline{\operatorname{cr}}(G)=(rs-1)(rs-2).
$$

The ordinary count charges every crossing. The independent odd count charges an unordered pair only if its edges have no common endpoint and cross an odd number of times. The paper permits repeated crossings and crossings of adjacent edges. The overline denotes the ordinary minimum with straight edges.

## A bound for other deletions

Delete $t\le 2r$ edges having different left endpoints. The right endpoints may repeat. The independent odd crossing number is at least

$$
(rs-\lfloor t/2\rfloor)(rs-\lceil t/2\rceil).
$$

For $t\le\min(r,s)$ this improves the best bound in the linear family discussed on [page 2](manuscript/paper.pdf#page=2) by $\lfloor t^2/4\rfloor$. When one side has five vertices, the lower bound for three independent deletions already follows from [Nie](https://github.com/GhoulRabbit/independent-odd-crossing-lemmas/blob/b43fbfb050f53e73157c103ab8425143f417f95b/paper.tex). The general inequality can be strict. Four independent deletions in a five-by-five graph leave at least five odd pairs while the formula gives four.

The [two-edge proof](https://github.com/Myles-Math-Research/bipartite-crossings-minus-two-edges/releases/tag/v1.0.0) used the intact rows of an interpolation grid. The third deletion leaves too few of them. [Proposition 6](manuscript/paper.pdf#page=5) also uses the damaged rows. On such a row, one forced zero comes from the polynomial being tested. Its complementary zero comes from the test. This removes one node in both variables. The local test then uses a rectangular version of [Schaefer and Štefankovič's Corollary 4.1](https://arxiv.org/pdf/2611.21516v1#page=6).

## Lean proofs

| Statement | Checked scope |
| --- | --- |
| [`Plane.deletion`](M3.lean#L2057) | General lower bound on every allowed integer polygonal drawing, with independent pairs counted once |
| [`Plane.exact_main`](M3.lean#L2818) and [`Plane.minima`](M3.lean#L2835) | All three-edge matchings, both lower bounds, one clean straight witness, and least values |
| [`Plane.affine_exact`](M3.lean#L3125) | The same bounds with actual open-segment intersections in any linearly ordered field, for integer coordinates |
| [`detector`](M3.lean#L848) and [`recover`](M3.lean#L1208) | A separate differentiation proof of the prescribed-zero test and recovery on every row |

All names have prefix `M3.`. See the [verification map and fixed definitions](REPRODUCE.md). The transition from continuous drawings to polygonal routes is a [paper proof](manuscript/paper.pdf#page=11). The two-disk drawing and the explicit numerical scales are also outside Lean.

## Why combining subgraph bounds still leaves a gap

In the seven-by-seven example the best value of the linear family on page 2 is 54. A [fractional certificate](supplement/README.md) shows that imposing these bounds on every subgraph still permits a total of 54, even with extra two-deletion constraints. This test concerns real linear inequalities. It does not produce a drawing or address parity or integrality arguments.

## Reproduce

In a pinned Lean 4.33.1 and Mathlib environment, run `bash verify.sh`. For the independent small checks, run `python3 -B check.py`. To print integer coordinates for the seven-by-seven example, run `python3 -B check.py 3 3`. See [reproduction instructions](REPRODUCE.md) for inputs and the paper build.

This independent preprint has not undergone peer review. We make no priority claim. OpenAI Codex assisted with the research, formalization, checks and writing. Original code is [MIT licensed](LICENSE). Original prose and figures are [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [attribution and third-party terms](THIRD_PARTY.md).
