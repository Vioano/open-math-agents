# A033616 independent mathematical verification

Final assessment: **countable as a complete computer-assisted mathematical proof for the graph in the registered statement**, including Barker's generating function and the Sloane–Zimmermann recurrence at every stated index. Lean formalization and platform acceptance are separate statuses. No worldwide-priority guarantee is made.

The verifier did not generate the graph/fan candidate or participate in the author's implementation. Primary adjacency and the OEIS formula were fetched independently. The existing integer Bellman verifier was reused only after reviewing its finite-to-infinite argument. The integer-polynomial assembly and exported support/path certificate checker in this directory were independently written by the verifier.

## Primary inputs and graph identity

`original-statement.lean` is the independently obtained proposed statement from ColeBallard commit `e845b0f7fc4debe29dacc3fa59422e774741baf6`, Git blob `93cc6562849665c8e4b012fea7f27b0307b0fbc1`. Its root is T1 at quotient label zero. Its recursive finite balls count the ordinary graph-distance shells; no alternative root or graph was substituted.

The 384 directed neighbors were independently parsed from this statement and matched exactly to the package's 192 unoriented voltage edges. There are 96 labels, each of degree four. The independent Bellman-series run takes its adjacency directly from those parsed source rows, rather than reading the author's edge file as its input.

Sources: [original statement](https://github.com/ColeBallard/open-math-agents/blob/e845b0f7fc4debe29dacc3fa59422e774741baf6/statements/oeis-a033616.lean), [PR 140808](https://github.com/lefttosolve2/open-math-agents/pull/140808), [OEIS primary source](https://github.com/oeis/oeisdata/blob/main/seq/A033/A033616.seq), blob `bee6b3736e4c196bc77041833f04a0f24d67df50`.

## Fan, finite Bellman certificate and infinite extension

The exact fan verifier passed: 50 distinct rays; 96 positively oriented determinant-one cones; 144 consistently paired walls; 96 supporting facets; all 4,560 pairwise cone intersections are exactly their common faces. The opposite oriented incidences place the two incident cones on opposite sides of every wall. A missing open region would force a generic segment to exit through an unpaired boundary wall, so the finite fan covers all of R^3.

Unimodularity makes all barycentric coordinates integral on Z^3. On common faces the off-face coordinates are zero, so the global nonnegative coordinates are well defined. Clipping each at two gives exactly 1,445 anchors.

The 1,243,872 finite Bellman equations were rerun successfully. Every candidate value off the root is positive and one more than the least adjacent value. The finite torus only proposes anchor integers; correctness does not assume that torus distances equal infinite-graph distances.

For each coordinate, the maximum absolute gradient applied to an edge translation bounds its variation globally, including across faces. Outside the tested core, translating the vertex and all neighbors down one ray preserves their cones and clipped anchors and decreases all candidate distances by the same positive ray cost. The sum of the integral coordinates decreases. The translated points cannot become the exceptional root while this reduction applies. Thus every untested Bellman equation reduces to a tested one. Descending neighbors give a path of the certified length; the adjacent-value inequalities give the matching lower bound. This is an argument for all vertices, not extrapolation from the first 1,001 coefficients.

The first timed run took 1.78 seconds and had a reported peak memory footprint about 132 MB, with no swaps. Its raw output is in `bellman-verification.log`.

## Independent exact generating function and recurrence check

`independent_series.py` reuses the reviewed bounded integer Bellman routine with independently parsed original adjacency. It then independently assembles all 12 weight groups and 540 histogram coefficients using plain Python integer coefficient lists and a common product of ray factors. The resulting unreduced numerator and denominator both have degree 66.

The Barker expression is parsed from the independently fetched OEIS source. The cross product between these two rational functions is the exact zero polynomial, recorded as `[0]`. This establishes equality of the complete formal series, since both denominators have constant coefficient one. It does not depend on numerical evaluation, inferred recurrences, or a selected coefficient cutoff. The 49 displayed OEIS initial values and all 1,001 supplied b-file values also agree, as supplementary checks.

For the original order-21 recurrence, the checker independently parsed all 22 source coefficient polynomials. With R=Phi_5 Phi_7 Phi_9 Phi_10, it verified Q=(1-X)^3 R and reciprocity of R. Writing S(n)=R(E)a_n, the polynomial computation gives S(n)=152n^2+3040n+18212 for n>=1. The omitted numerator tails vanish at n=1,2; all higher n have the complete sum. Each source coefficient agrees symbolically with

    n * (A(n) * R_(j-1) - A(n+1) * R_j),
    A(n) = 38n^2 + 760n + 4553.

At n=0 every original coefficient has a factor n. Thus the recurrence holds on the entire range in the proposed statement.

## Separate affine-support and path certificate

The supplemental `verify_support.py` was reviewed and run, exporting the data in `support/`. Its search code is not assumed correct: `check_support_dump.py` independently checks those exported integer certificates against the original adjacency.

It verified 36,864 directed affine edge inequalities, root normalization, 138,720 tight anchor-label witnesses, 143,521 valid descending edges with every target present and the declared value decreasing by one, and 50 actual root-label translation walks of exactly the ray costs. All finite affine evaluations have a checked absolute bound of 372, so the integer array calculations are far from overflow. The independently reconstructed support histogram agrees exactly with the separate Bellman histogram.

The infinite argument is sound. The maximum of the feasible affine functions is a lower bound on graph distance. At each anchor-label pair one tight affine function has the correct slope simultaneously along every free ray, so the affine maximum grows by exactly the sum of their costs throughout that chart. For the upper bound, concatenate the root-label translation walks first, then translate the certified anchor path by their total displacement. This reaches the required label and position with precisely the same length. Root-label walks therefore suffice; no unsupported transfer to a different vertex label is required. The complete unimodular fan makes these charts a disjoint parametrization after identifying shared-face anchors.

This supplement supplies a genuinely different finite proof route; it does not rely on the torus candidate distances or the large Bellman core.

## Prior-work boundary

- Barker's formula is already explicitly attributed to December 19, 2015 in OEIS. The formula itself is not a new prediction.
- Sloane's 2018 OEIS text explicitly describes the recurrence as conjectural and cautions against using it to extend the sequence.
- Irvine, *Generating Functions for Coordination Sequences of Zeolites*, April 9, 2018, p.50, tabulates TSC T1 with the degree-26 numerator and periods 7,9,10. The introduction refers to the 1996 determination method; the inspected document gives the formula rather than a TSC-specific all-layer proof. [PDF](https://oeis.org/A008000/a008000_1.pdf).
- Grosse-Kunstleve, Brunner and Sloane, Acta Crystallographica A52 (1996), 879–889, explicitly call their results empirical in the Conclusions. TSC is absent from its list. [Authors' full text](https://neilsloane.com/doc/ac96cs/).
- Nakamura, Sakamoto, Mase and Nakagawa (2021), Theorem 1.1/2.2 and Definition 1.2, prove eventual quasi-polynomial behavior and rationality in general. That result does not identify this exact series starting at shell zero; the paper itself distinguishes existence from a practical calculation. [Primary paper](https://journals.iucr.org/a/issues/2021/02/00/pl5008/).
- Inoue–Nakamura, *Ehrhart theory on periodic graphs*, Algebraic Combinatorics 7(4) (2024), 969–1010, §5.3/Table 3, handle 49 tested and 22 successfully computed uniform carbon graphs. Here uniform means all vertices symmetric. TSC T1 and T2 already differ at shell three (16 versus 17), so TSC cannot be one of those uniform examples. The 2025 sequel's named 3D examples are K6 and CFS, not TSC. Their general algorithms are relevant prior methodology, not evidence for a previously proved TSC formula. [Authors' repository](https://github.com/yokozuna57/Ehrhart_on_PG).

The bounded search covered the primary OEIS entries, the proposed statement/PR, the 1996 text, Irvine's introduction and TSC table, the 2021 theorem, the 2024/2025 worked-example sections and authors' repository, and targeted public identifier/formula searches. No earlier TSC-specific complete proof was found in that scope. Unpublished work and unindexed literature remain outside this negative search claim.

## Reproduction and evidence

Use Python with NumPy and SymPy. Pass the solution package directory and the two original source files explicitly:

```sh
python independent_series.py PACKAGE original-statement.lean oeis.seq
python PACKAGE/verify_fan.py original-statement.lean
python PACKAGE/verify_support.py --dump support
python check_support_dump.py PACKAGE original-statement.lean support
```

The JSON output uses stable input names. `independent-series.json` records input hashes, the zero cross product and the symbolic recurrence checks. `independent-histogram.json` contains all 540 counts. `support-dump-check.json` records the separately checked path/support certificate. The verification logs contain only mathematical results and timing. `MANIFEST.sha256` freezes the review-owned files for archival; the solution package's shared checker/fan/edges are additionally bound by the stable hashes in `independent-series.json`.
