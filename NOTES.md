# Notes, problem 65, k = 3 (27 and 28 December 2026)

## What is claimed and how sure it is
* Reduction to finitely many inequalities (PROOF.md, Sections 2 to 5): proved by hand by the program that wrote it, reread completely once more on 28 December; no human has checked it.
* The inequalities at the leaves of the 13 trees: proved by computation, two programs.
* The estimates for the size of the trees for girth 8, 10, 12: numerical evidence only, with relative errors near 100 %.
* The girths 8, 10 and 12 are open. (∗) for all n is not claimed anywhere.

## Sources opened
* Psykovsky, doi:10.5281/zenodo.25189121 (paper and supplement). Theorem 6.1: a counterexample for k = 3 with the least order has girth at least 7. Theorem 8.1: minimum degree at least 4 and girth at least 17 give s > 5/12. The walk test is his method (Sections 7 and 8), the tag test, the circumference criterion and the density table are his (Sections 2 to 4); an earlier version of our text claimed the walk test and the circumference criterion as new, which was wrong. `Programme.md` and `Forks.py` of the supplement contain a conditional calculation for girth 7, "not asserted in the paper". Section 11 says that the girths 7 to 16 remain and why the method for k = 2 does not settle them. We did not check the computer part of Theorem 6.1.
* Milojević, Montgomery, Pokrovskiy, Sudakov, arXiv:2609.26401: all k ≥ k_0.
* erdosproblemaday.com, submissions cpywbn, xxykjm (n ≤ 4k + 1), jnef9s (k = 2, uniqueness and gap), ngdag9 (growth with the girth), xy4hdv (k = 3, n ≤ 55; n ≤ 139 if Psykovsky's Theorem 6.1 is used).
* erdosproblems.com was not opened (its robots file asks AI agents not to read it).

## Searches for earlier work (28 December 2026, 04:01 to 04:24, repeated before the end; see the last section)
* GitHub code and repositories: 65 with 'cycle lengths': two repositories on the first question (vibemathing/problem-um-ep-65…, nyapicom/erdos65-cycle-lengths), nothing on k = 3. lefttosolve2/open-math-agents: Lean reductions for the second question, no girth result. rjwalters/lean-genius erdos-65-oq-03: not related.
* List of known claims: open; Gyárfás–Komlós–Szemerédi, Liu–Montgomery, Milojević et al.
* DataCite (contains Zenodo), three queries on cycle lengths, harmonic sum and girth: only Psykovsky is relevant.
* OpenAlex answered with error 429, so that part is missing.

## What was tried
1. The method of Psykovsky with out-degree 3 alone. It fails for lists such as {16} and all even lengths from a to 2a − 2, because 3^{b(a)} grows faster than z^{a/2}. This is the reason for the walk test. It comes from Sections 7 and 8 of Psykovsky's paper (k = 3, girth at least 17) and uses that few cycle lengths make two random paths to the same end unlikely.
2. Trees with one length per branching. The nodes `R` and `S` (an interval contains at least one cycle length) made the trees smaller: girth 11 from 16 886 to 13 681 leaves, girth 13 from 9 970 to 3 557, girth 14 from 92 387 to 63 239. (The other changes of the programs contributed too; the effects were not separated.)
3. The circumference test first treated only the lengths in P. Now undecided lengths are treated as possible, so fewer branchings are needed.
4. A longer finite part of the walk recursion with undecided even lengths. Little gain, not used.
5. Girths 8, 10, 12. Runs that were stopped without an end: girth 8 after 876 211 tag leaves (that version also left 1 125 leaves open), girth 10 after 2 475 663 tag leaves, girth 12 after 1 233 882 tag leaves and 131 087 walk leaves (the last two with an older version of the search). Random sampling of the trees gave, in leaves: girth 12: 1.3e7 ± 1.2e7, 2.2e7 ± 1.8e7, 7.0e7 ± 6.8e7; girth 10: 2.5e9 ± 2.5e9, 6.4e9 ± 6.3e9; girth 8: 1.4e9 ± 1e9, 1.5e10 ± 0.6e10. On trees of known size the sampling was too large by a factor of 2 to 3. For girth 6 no sample ended.
   What is missing there: a bound for the density or for the tags that is good when C contains long pieces of an arithmetic progression, such as {10, 12, 14, 24, 34, 44, 54, 64, …} or {8, 10, 20, 32, 36, 66, 100, 134, 168, …}.

## Errors found and corrected on the way
* The range of y in the unbounded last step was not closed, and m_1 ≥ h_0 was not checked. Both programs check these now.
* The Rust program accepted lines with additional fields. The tree in question was valid, but the format was not; now the number of fields is checked.

## Tests of the bound for all large h
* `tests/test_large.cpp` was added last. Both checkers use the same formulas for Section 3.3, so a direct comparison was needed: for a given finite C the inequalities (3.6), (3.7) are evaluated for every h without the simplifications of 3.3. With 25 leaves per certificate (2 184 sets C, 567 840 values of h) there was no failure. With a false claim (z³ in place of z and T/2 in place of T) the same program reported 1 492 failures for 80 sets, so it can detect an error.
* An older test compared the recursion of Section 3.2 with the true values M_h in small graphs of minimum degree 4 (blocks K_{4,4}, K_5, circulants). It found no violation, but the recursion proved nothing better than M_h ≤ M_{h−1} for those graphs, so this test says nothing, and it is not included.

## Doubts
* Both programs follow the same formulas. A mistake in Sections 2 to 5 would be found only by the tests on graphs, which are small, or by a reader.
* The least margin of a walk leaf in the second program is 2.4e-07. This is far above the rounding errors (about 1e-12), but the parameters are not generous.
* The density computation (Section 5.2) is the most complicated program. The two versions were written separately and both prove the bound at every tag leaf of the certificates; the controls compare the second one with K_{3,m}, the Petersen graph and the Heawood graph.
* The tests of the inequalities use random graphs of moderate size. Graphs that satisfy all hypotheses of Theorem 1 do not exist (that is the theorem), so the tests are for the lemmas one by one.

## Searches repeated at the end
28 December 2026, 06:19 to 06:23. Nothing on girth 7 to 16 for k = 3 was found.
* Site: list of submissions for 65 and the working report (n ≤ 10, exhaustive). For each submission, what it proves and why Theorem 1 is not contained in it:
  * cpywbn, xxykjm (F. Moreno Ruiz): every k ≥ 2 for n ≤ 3k + 1 and n ≤ 4k + 1. For k = 3 only n ≤ 13; Theorem 1 has no bound for n.
  * jnef9s (J. Lopez): uniqueness and a gap for k = 2. Nothing for k = 3.
  * ngdag9 (ToskElCalcetin): for density above α > 1 and girth g ≥ 1602K², s(G) ≥ g/(40000K³), K = ⌈1/(α − 1)⌉. For density near 3 this exceeds 5/12 only for girth above 16 000.
  * xy4hdv (jartox11): k = 3 for 6 ≤ n ≤ 55 (n ≤ 139 with Psykovsky's Theorem 6.1). A bound for n, not for the girth.
* `ops` scripts: list of claims (open, three claims, all known), partials (open, 4 counted, 1 set aside), DataCite titles with 65, file trees of public collections (lefttosolve2/open-math-agents, rjwalters/lean-genius, grandchallenge/MATH-PROGRAMME: no result for k = 3), GitHub code and names for 65 with 'cycle lengths'.
* GitHub by name: 'psykovsky', 'psykovsky cycle', 'harmonic cycle lengths', 'erdos hajnal cycle', 'reciprocal cycle lengths', 'cycle spectrum girth', 'milojevic montgomery', 'pokrovskiy sudakov', 'harmonic sum cycle', 'erdos 65', 'cycle lengths girth', 'erdos cycle lengths', 'gyarfas komlos szemeredi', 'cycle lengths question'. Two repositories not seen before, both opened (one branch each): wyattfleetcontrols/harmonic-cycle-lengths (complete multipartite graphs; small vertex cover; k ≥ 4 with n ≤ 2k + 4) and arhancanli/quantavane-harmonic-cycle-lengths (all graphs with n ≤ 11).
* DataCite: 'cycle lengths reciprocal sum girth', 'harmonic sum of cycle lengths', 'distinct cycle lengths sparse graphs minimum degree', 'Erdős Problem 65', 'harmonic sum of cycle lengths girth'. Relevant: only Psykovsky and Milojević et al. The records "Working Notes in Mathematics and Statistics" (T. Rudd) appear for the last query; the description of the newest one mentions girth only for a bound on C₄-free graphs.
* 07:08: the list of submissions and the GitHub names once more, nothing new for k = 3. Javilop/erdos-65-cycle-gap (one branch, last change on 27 December) is about 2n − 4 edges, that is k = 2; its new certificates for girths 7 to 67 belong to that case.
* az9713/proof-foundry (section on problem 65, marked unverified there): mostly k = 2; for k = 3 an exhaustive check of minimum degree 3 for n ≤ 8 and a conditional reduction. Nothing by girth for k = 3.
* OpenAlex answered 429 again; this part is missing.

## Review before publication
28 December 2026. A second run of Claude Opus 5.6, separate from the one that wrote this package, acted as referee. It is not a human review.
* Verdict: no error found in the mathematics; the credits were wrong in body.md and incomplete in PROOF.md. The credits were replaced by the referee's wording.
* Checked by hand: all formulas of Sections 2 to 5 were derived again. Both checkers were read completely; they compute the formulas of the text.
* Runs: `run_all.sh quick`, and both checkers on the certificates that the quick mode leaves out (7, 9, 11, 13, 14), so all 13 certificates were accepted again by both programs.
* A third checker, written by the referee in Python from the text (not included here): all 69 006 tag leaves confirmed, given the density claims; 613 of the 60 594 walk leaves confirmed (all for girths 17, 19, 20 and at least 21, samples for the others); all density lists for girths 5, 13, 15, 16, 17 and 18, samples for 7, 9, 11 and 14 (1 100 of 33 364). For the density lists except girths 5 and 17 it took the final table from the C++ program and checked only that the table is closed. On 115 damaged certificates of girth 5 the three programs always gave the same decision.
* Attempts to refute (3.6), (3.7), M_h ≤ F_h, (4.1), (4.2) and Lemmas 4 to 7 on graphs: no failure. The true values in (3.6) and (3.7) were at most 1/2 and 1/5 of the bounds, so an error in a constant by a factor below 2 would not be seen this way. The test of M_h ≤ F_h was weak, because in those graphs the bound never improved on M_{h−1}.
* Not checked: Psykovsky's Theorem 6.1 (used only in the last part of Corollary 3), `code/search.cpp` (not needed for the proof), the longer random tests of the full mode, the final two-end bound of the tag test on graphs, and Lemma 8 on graphs (its hypothesis never occurred in the random examples; it rests on the proof by hand).
* Known gaps in the controls: three controls ("open leaf", "last branch left out", "a range replaced by its first length") are rejected only because of the format; there are no controls with damaged parameters of a walk leaf, and none for the density computation of the C++ program.
* `attTest` in `code/leafa.h` follows the same steps as `cross` in Psykovsky's Harmonic65.cs (Apache-2.0). It was written from the text of Section 4.1 of the paper, before the source of `cross` was opened; only the credit was added to the file after the review (a comment, no change of the program).
* Changes made after the review: neutral wording for the credits to Psykovsky's paper; the first item of Section 7 of `PROOF.md` now says that we do not know whether the method is sufficient for girths 8, 10 and 12.

## Change after the first commit

On Linux the C++ checker came close to its own limit for density claims (9 943 of 10 000 states), because one sort left the order of equal elements to the C++ library. That sort now has a complete order, and the limits are 60 000 states and 30 000 000 steps. The limits only decide when the program gives up; they do not affect whether an acceptance is correct. The files in logs/ are from the version before this change. The corrected C++ program accepted all 13 certificates on Linux (g++ 12.2) with the same numbers of leaves.
