# How to verify the results

The [paper](manuscript/paper.pdf) proves the results for simple continuous arcs. The [fixed statement](statement.lean) specifies the polygonal model. Read its definitions and quantifiers before inspecting the proof. No comparison service or problem platform is required.

## Toolchain

We used Lean 4.33.1, Linux x86-64, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with [Mathlib at 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). See the [dependency revisions](verification/versions.txt). The source imports only Mathlib modules. It is self-contained with those dependencies. No M2 proof file, generated table, external solver or Tectonic installation is needed to verify the Lean file.

With the specified Lean on PATH and compiled Mathlib and dependencies on LEAN_PATH, run from this directory on Linux with Bash, Python 3.10 or later, and GNU core utilities. The paper build uses Python 3.11 or later.

```bash
sha256sum -c SHA256SUMS
bash verify.sh
```

If working from a separate built Mathlib checkout on that revision, an alternative is

```bash
proof="$PWD"
cd "$MATHLIB_DIR"
git rev-parse HEAD
lake env bash "$proof/verify.sh"
```

The tested path uses prebuilt dependencies. `verify.sh` checks the specification digest, compares its entire prefix through the end of namespace `Plane` with [the start of the proof](M3.lean#L1), screens for common proof escapes, then invokes Lean with one worker, `autoImplicit=false` and `relaxedAutoImplicit=false`. It requires success without warnings, and checks 24 axiom reports for exactly `propext`, `Classical.choice`, and `Quot.sound`. The [recorded output](verification/lean.txt) includes the two statement definitions and theorem types. A text scan cannot replace kernel checking or review of the definitions.

For an additional check with the bundled Lean checker, run `bash replay.sh` in the same environment. It recompiles to an isolated temporary object and runs `leanchecker -v M3`. This targets declarations of M3 on top of trusted imports. It uses the same Lean kernel implementation. It does not recheck the entire dependency chain or provide a comparison against a separately formalized continuous-path specification.

## Where to look

All names below have the prefix `M3.`.

| Paper | Lean entry points | Content |
| --- | --- | --- |
| Definitions | [`Plane.On`](M3.lean#L72), [`Plane.once`](M3.lean#L87), [`Plane.Clean`](M3.lean#L100) | A finite integer route per present edge. Independent segments must be generic. A clean witness has single segments, mixed noncollinearity and no triple concurrence of independent lines. |
| Lemma 5 and Section 5.1 | [`detector`](M3.lean#L848), [`differentiate_twice`](M3.lean#L778), [`Coordinates.make`](M3.lean#L1552) | One prescribed missing column or none. The coefficient field and derivations are constructed in the proof. |
| Proposition 6 | [`cut`](M3.lean#L1076), [`local_test`](M3.lean#L1109), [`all_rows`](M3.lean#L1168), [`recover`](M3.lean#L1208) | Cover reversed missing positions, recover both kinds of damaged rows, then divide. |
| Lemma 4 and Theorem 2 | [`free_grid`](M3.lean#L1379), [`orthogonal`](M3.lean#L1269), [`two_families`](M3.lean#L975), [`field_bound`](M3.lean#L1426) | Explicit coordinate functions and determining subsets give the dimension inequality needed in the proof. The conditional field bound alone is not the drawing theorem. |
| Section 5.2 | [`Plane.segment_formula`](M3.lean#L1719), [`Plane.crossing_formula`](M3.lean#L1773), [`Plane.array`](M3.lean#L1799) | Crossing parity from segment orientations, endpoint comparisons and heights. |
| Theorem 2 | [`Plane.lower_from_route`](M3.lean#L1958), [`Plane.deletion`](M3.lean#L2057), [`Plane.affine_deletion`](M3.lean#L3116) | The drawing controls the parity matrix. The final statements have no pairing, detector, dimension, parity or interpolation hypothesis. Only the first projection of the holes has to be injective. |
| Section 3 | [`Plane.fit_three`](M3.lean#L2141), [`Plane.placement`](M3.lean#L2514), [`Plane.clean_drawing`](M3.lean#L2539), [`Plane.two_count`](M3.lean#L2616), [`Plane.product_sum`](M3.lean#L2707), [`Plane.count_formula`](M3.lean#L2807) | Arbitrary prescribed matching, integer placement with two successive scales, both pairings, multiplicities and exact sum. |
| Theorem 1 | [`Plane.exact_main`](M3.lean#L2818), [`Plane.minima`](M3.lean#L2835), [`Plane.affine_exact`](M3.lean#L3125) | The first conjunct of each exact theorem applies to every allowed drawing. The second supplies a single clean drawing attaining both counts. The least-value theorem includes a straight minimum. |
| Geometry | [`Plane.crosses_iff`](M3.lean#L2963), [`Plane.unique_hit`](M3.lean#L2977), [`Plane.no_common_interior`](M3.lean#L3005), [`Plane.hit`](M3.lean#L3036) | For generic segments, strict straddling is equivalent to an actual common point in both open segments, and that point is unique. A common interior point of three independent edges is excluded for clean drawings. |

The two classes have separate indices starting at zero. A path can be nonmonotone, self-intersect or retrace a segment. For each independent edge pair all segment pairs have four different abscissas and four nonzero mixed orientation tests. A repeated visit counts with multiplicity. Adjacent crossings can occur. The unordered sum chooses one lexicographic order. The auxiliary count in the affine statements charges a pair of segments once if their open parts meet in exactly one point. For generic independent segments it agrees with strict straddling. In a clean witness adjacent segments have disjoint interiors. These facts suffice even though neither count models overlapping adjacent arcs as ordinary drawings.

The proof uses natural-number subtraction. For $r,s\ge2$ and $t\le2r$ both factors in Theorem 2 are positive, so truncation has no effect. The final theorem types use integral endpoints even when the affine field is the real field.

**Outside Lean.** The passage from arbitrary proper-crossing simple arcs to generic integer polygonal routes is the [last part of Section 5.2](manuscript/paper.pdf#page=11). The alternative arguments using the cited intersection matrix and local theorem, prior results, optimization comparison, boundary discussion, explicit choices of scales, two-disk construction and specialization example are mathematical or computational checks outside the Lean statements. There is no claim of an end-to-end continuous-path formalization.

## Independent subgraph comparison

The [supplement](supplement/README.md) checks a fractional solution for the seven-by-seven example. It has two separate checks. From the repository root run `python3 -B supplement/subgraph.py` and `lean -j1 supplement/Relaxation.lean`. The two commands use the standard libraries of Python and Lean respectively. The main proof does not import the supplement.

## Small checks and coordinates

Run `python3 -B check.py` with assertions enabled. The [recorded checks](verification/checks.txt) use only the standard library.

- For the smallest full and deleted rows the program constructs the tournament pairing matrix for every orientation. It specializes the nodes in the polynomial ring over the two-element field and clears all denominators using one Vandermonde factor per set of weights. It also verifies an explicit singular specialization.
- The program checks the parameter comparison on 484 input pairs, the nine segments inside each disk and 98 straight layouts on 49 sizes. It solves the line equations using integers, reduces intersection coordinates and checks that all crossing points are different. The sampled layouts serve as diagnostics.
- `python3 -B check.py 3 3` prints the points for $r=s=3$. A [captured example](verification/example.txt) is provided. The labels are decimal and coordinates are signed hexadecimal. A line `L 2 ...` describes left vertex 2. Join every left and right vertex except equal labels 0, 1, 2. To choose arbitrary deleted pairs, use `from check import coordinates` and call `coordinates(3,3,[(1,0),(6,4),(2,5)])`. Each argument pair is ordered left then right.

To rebuild the paper, see [manuscript/BUILD.md](manuscript/BUILD.md). Use the exact style revision and set `SOURCE_DATE_EPOCH=1798681511` for the recorded build timestamp. The style file is omitted from this package. The PDF itself is included.
