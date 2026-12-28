**Statement.** The second question of Problem 65 asks whether, among graphs with n vertices and a given number of edges, the sum s(G) = Σ 1/ℓ over the different cycle lengths ℓ of G is smallest for a complete bipartite graph. Exact form: does n ≥ 2k and e(G) ≥ k(n−k) imply s(G) ≥ s(K_{k,n−k}) = 1/4 + 1/6 + … + 1/(2k)? This is a partial result on the case k = 3, for every n but only for some girths.

**Known.** All k ≥ k_0, with k_0 not specified (Milojević, Montgomery, Pokrovskiy, Sudakov, arXiv:2609.26401). k = 2 for every n (V. Psykovsky, doi:10.5281/zenodo.25189121). Every k ≥ 2 with 2k ≤ n ≤ 4k+1 (submission xxykjm). For k = 3: n ≤ 55 (submission xy4hdv); and Psykovsky proved that a counterexample with the least number of vertices has girth between 7 and 16. The supplement has a conditional calculation for girth 7, not claimed as a result.

**Result.**

> **Theorem 1 (computer-assisted).** Let G have n ≥ 6 vertices, at least 3n − 9 edges and s(G) ≤ 5/12, and let every set of m vertices with 6 ≤ m < n span at most 3m − 10 edges. Then the girth of G is 3, 4, 6, 8, 10 or 12.

> **Corollary 2.** Every graph with n ≥ 6 vertices and at least 3n − 9 edges that has no cycle of length 3, 4, 6, 8, 10 or 12 has s(G) > 5/12 = s(K_{3,n−3}).

> **Corollary 3.** A counterexample for k = 3 with the least number of vertices has girth 3, 4, 6, 8, 10 or 12, and by Psykovsky's theorem girth 8, 10 or 12.

So the girths 7, 9, 11, 13, 14, 15 and 16 are excluded for a least counterexample; before, 7 to 16 were open. Theorem 1 and Corollary 2 do not use Psykovsky's theorems, but their proofs use the same methods. The last part of Corollary 3 uses the theorem for girth at most 6, whose proof we have not checked. The case k = 3 stays open for the girths 8, 10 and 12.

**Method.** G has minimum degree at least 4. The proof is a binary tree of cases such as "the length c is / is not a cycle length of G". The reciprocals of the lengths that are present, and of all unknown ones, sum to at most 5/12. Each leaf is refuted by one of two tests.
1. *Walk test* (after Psykovsky, Sections 7 and 8). It uses only minimum degree ≥ 4. Take a random walk that never turns back. Let M_h be the largest probability that its first h steps are a path to a given vertex. Two independent paths of length h with the same ends and different first edges meet in a way that gives a cycle of one of a few lengths t + j, h ± e or 2h − u. If few such lengths are available, then M_h is much smaller than M_{h−1}. This gives a bound M_h ≤ F_h for all h, with a weight for the lengths that are not yet decided. If Σ M_{a−1} over the cycle lengths a is small, the walk has a positive probability to be a path for every number of steps, which is impossible in a finite graph. One such test settles all girths ≥ 21.
2. *Tag test.* This is Psykovsky's method for k = 2, with out-degree 3 in place of 2: orient the edges, take a breadth-first tree, and bound the weighted number of the other edges by the number of available even cycle lengths. The shortest lengths are paid together, by a bound for the number of edges in graphs all of whose cycle lengths belong to a given finite set. For the longest cycle of a tree with short chords we use its criterion and give a proof.

Both tests bound the total effect of the unknown large lengths by the remaining sum of reciprocals, so n and the cycle lengths are not limited.

**How to check.** `PROOF.md` has all statements used by the tests, with proofs by hand. The certificates have 129 600 leaves in total. Two separately written checkers (C++ and Rust) verify every leaf with floating-point numbers rounded outward. `sh run_all.sh` takes about 41 minutes; `sh run_all.sh quick` takes about 3 minutes. Both also test the inequalities on small graphs and run controls with damaged certificates. The points to check first are Lemma 2, Lemma 3 and Section 3.3 (the bound for all large h), and Lemma 8.

**What is not ours.** Both tests come from Psykovsky's paper. The walk test follows its Sections 7 and 8 (k = 3, girth ≥ 17): the numbers M_h, the potential h·p_h, the form of the bound, two independent paths, the budget with a price and the survival argument. The tag test, the circumference criterion and the density table follow its Sections 2 to 4. The reduction to girth ≥ 7 is also from there. New, as far as we know: in the walk test, pairs of paths that differ only in the first edge, the product bound, the recursion for small h and further excluded lengths; in the density table, conditions for pairs of edges; certificates with intervals; and the exclusion of girths 7, 9, 11, 13, 14, 15 and 16.

**Status.** Partial result, computer-assisted; k = 3 is not settled. We searched GitHub, DataCite (with Zenodo) and the submissions on this site on 28 December 2026 and found no proof for any girth from 7 to 16. Claude Opus 5.6 (in Claude Code) wrote the proof, the programs and this text at the request of Daniel Seijo. No human mathematician has checked it.
