# Erdős problem 65, second question, k = 3: a least counterexample would have girth 8, 10 or 12

s(G) is the sum of 1/ℓ over the different cycle lengths ℓ of G. The question for k = 3, in the form with the exact number of edges of K_{3,n−3}: do n ≥ 6 and e ≥ 3n − 9 imply s(G) ≥ 5/12 = s(K_{3,n−3})?

**Theorem 1 (computer-assisted).** Let G have n ≥ 6 vertices, at least 3n − 9 edges and s(G) ≤ 5/12, such that every set of m vertices with 6 ≤ m < n spans at most 3m − 10 edges. Then the girth of G is 3, 4, 6, 8, 10 or 12.

**Corollaries.** (a) A graph with n ≥ 6 vertices and at least 3n − 9 edges that has no cycle of length 3, 4, 6, 8, 10 or 12 has s(G) > 5/12. (b) A counterexample to the question for k = 3 with the least number of vertices has girth 3, 4, 6, 8, 10 or 12. With the theorem of V. Psykovsky (doi:10.5281/zenodo.25189121) that its girth is at least 7, the girth is 8, 10 or 12. Before, the girths 7 to 16 were open. The question for k = 3 and all n is not answered.

* `PROOF.md`: statement, earlier work, reduction by hand to finitely many inequalities, certificates, limits.
* `cert/`: one certificate (a binary tree of possible sets of cycle lengths) for each of the girths 5, 7, 9, 11, 13, …, 20 and one for all girths ≥ 21.
* `code/check_a.cpp`, `code/leafa.h`: first checker (C++). `code/checkb/main.rs`: second checker (Rust), written separately. `code/search.cpp`: the search, not needed for the proof.
* `tests/`: tests of the inequalities of the proof on graphs and on explicit sets of cycle lengths, a test of the logic of the trees, and controls with damaged certificates.
* `run_all.sh`: runs everything (about 41 minutes); `sh run_all.sh quick` takes about 3 minutes. Needs a C++17 compiler, rustc 1.86 or newer (tested with 1.101; the 1.63 of Debian 12 is too old), xz and perl. Non-zero exit status if something fails. `logs/`: output of the last complete run.
* `NOTES.md`: sources, searches, attempts, doubts, review before publication.

**Credit.** The methods are largely those of Psykovsky; see `PROOF.md`. The function `attTest` in `code/leafa.h` and the corresponding part of `code/checkb/main.rs` implement the test for girth 12 that is described in Section 4.1 of that paper (© 2026 Vasily Psykovsky, paper CC BY 4.0, programs of the supplement Apache-2.0). They were written from the text of the paper; no code was copied.

**Use of AI.** Claude Opus 5.6 in Claude Code wrote the proof, the programs and the text at the request of Daniel Seijo. No human mathematician has checked it.
