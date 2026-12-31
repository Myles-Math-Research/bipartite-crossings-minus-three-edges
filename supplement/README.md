# Why subgraph bounds can stop at 54

In the [paper](../manuscript/paper.pdf), seven vertices on each side with three independent edges missing require 56 crossings. Could one obtain 56 just by applying the linear bounds on page 2 to many smaller subgraphs and adding the inequalities? **The resulting real linear relaxation has minimum 54.** This supplement supplies a fractional solution, separate from the proof of the paper. Parity, integrality, other inequalities or a different reduction could impose further restrictions.

## The relaxation

Label both vertex classes from 0 to 6. Omit $(0,0),(1,1),(2,2)$. Associate a nonnegative variable to each unordered pair of distinct edges. In each subgraph sum the variables for pairs with both edges present. For $k,l$ chosen vertices on the two sides and $e$ retained edges, let $t=kl-e$. Impose the following lower bounds on this sum.

1. Use the linear family in [Section 1.1](../manuscript/paper.pdf#page=2), from [Hungerländer, Theorem 3](https://arxiv.org/pdf/2612.44886v1#page=3), with nonnegative integers $i,j$ satisfying $i<k$ or $j<l$. Each bound is $ij((k-1-i)(l-1-j)-t)$. A positive value requires $0<i<k-1$ and $0<j<l-1$.
2. For odd $k,l\ge3$ and two missing independent edges also impose $(\lfloor k/2\rfloor\lfloor l/2\rfloor-1)^2$ from the [two-edge result](https://github.com/Myles-Math-Research/bipartite-crossings-minus-two-edges/releases/tag/v1.0.0). The checks impose this number even for two missing edges sharing an endpoint. That extra numerical test is stronger than needed here. We do not invoke a matching theorem for adjacent deletions.

The first family concerns ordinary crossing counts. We give adjacent pairs weight zero. The solution thus also works if a valid inequality uses only independent pairs. No extension of an ordinary crossing theorem to independent odd crossings is assumed. The full graph with $i=j=3$ already requires a sum of at least 54.

## The weights

For an independent pair, intersect its two row labels with $\{0,1,2\}$ to obtain $R$, and do the same for its column labels to obtain $C$. Let $a,b$ be their sizes in increasing order and let $h=|R\cap C|$. The digits in each column heading are $a,b,h$. Give each pair the indicated numerator divided by 38.

| Type | 000 | 010 | 020 | 110 | 111 | 120 | 121 | 221 | 222 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Numerator | 7 | 2 | 4 | 2 | 2 | 3 | 1 | 1 | 2 |

The numerators sum to $2052=38\cdot54$ over all unordered pairs in the graph. The entries satisfy even the individual upper bound of one. Such a fractional solution need not correspond to any drawing.

## How to cover every edge subset

Choose any two vertex sets. First retain every available edge. Write $S$ for the sum of all pair numerators and $P$ for the largest sum incident to any one edge in this induced subgraph. Removing any further $d$ edges decreases the sum by at most $dP$. Each surviving edge has at least $e+1-k-l$ independent partners since it has at most $k+l-2$ other edges sharing a vertex. Each independent pair has numerator at least one. Consequently the remaining sum of numerators is at least

$$
\max\{0,S-dP,e(e+1-k-l)/2\}.
$$

The checks compare this expression with 38 times each required target, for every possible $d$. If a side has fewer than three vertices, the linear family has no positive bound and the extra two-edge test does not apply.

Run the following from the repository root.

~~~sh
python3 -B supplement/subgraph.py
lean -j1 supplement/Relaxation.lean
~~~

- [Python](subgraph.py) uses all $99^2$ labeled choices of vertex sets of sizes at least three. There are 159,255 checks with the deletion counts included. Of these, 46 use the independent-partner estimate. See the [recorded output](subgraph.txt). Use Python with assertions enabled.
- [Lean](Relaxation.lean) evaluates a smaller table with the kernel in Lean 4.33.1. The original three affected labels may be permuted simultaneously, the remaining four labels independently on each side. By symmetry take $k\le l$. Keep first the common affected labels, then those exclusive to the left, then those exclusive to the right. Choose initial intervals of the unaffected labels on each side. These are the representatives in `casesFor`. For two present independent edges, $h$ counts the absent entries among the two other corners of their rectangle. `loads` counts each pair twice, so the multiplier is 76. The five [axiom reports](relaxation.txt) are empty.

The reduction to the finite table and the two estimates above are arguments in this note. Lean checks the table. The candidate weights were found using SciPy. Verification needs no optimization software. See the [rights and sources](../THIRD_PARTY.md) for the scope of the licenses.
