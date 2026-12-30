# Erdős problem 65, second question, for k = 3: girth of a least counterexample

For a finite graph G let s(G) = Σ 1/ℓ, summed over the different lengths ℓ of the cycles of G. n is the number of vertices, e the number of edges.

## 1. Statement and what was known

The second question of the problem (Erdős and Hajnal) asks whether, among the graphs with n vertices and kn edges, the sum s(G) is smallest for a complete bipartite graph. In the exact form: if n ≥ 2k and e(G) ≥ k(n − k) = e(K_{k,n−k}), is s(G) ≥ s(K_{k,n−k}) = 1/4 + 1/6 + … + 1/(2k)? For k = 3 this is

> **(∗)** n ≥ 6 and e ≥ 3n − 9 imply s(G) ≥ 1/4 + 1/6 = 5/12.

Known results used or compared here:

 * A. Milojević, R. Montgomery, A. Pokrovskiy and B. Sudakov, arXiv:2609.26401: the statement holds for all k ≥ k_0, with k_0 not specified. So k = 3 is not covered.
 * V. Psykovsky [P], https://doi.org/10.5281/zenodo.25189121: the statement for k = 2 and every n (Theorem 1.1, computer-assisted). For k = 3: a counterexample with the least number of vertices has girth at least 7 (computer-assisted because it uses the case k = 2), and girth at least 17 is impossible (computer-assisted). So for k = 3 the girths 7, …, 16 were open. The supplement of [P] has a conditional calculation for girth 7, not claimed there as a result.
 * F. Moreno Ruiz, https://erdosproblemaday.com/submission/xxykjm: every k ≥ 2 with 2k ≤ n ≤ 4k + 1, so n ≤ 13 for k = 3.
 * jartox11, https://erdosproblemaday.com/submission/xy4hdv: k = 3 and 6 ≤ n ≤ 55, with uniqueness.
 * Exhaustive computations for all k and small n: n ≤ 10 (working report of erdosproblemaday.com) and n ≤ 11 (A. Canli, https://github.com/arhancanli/quantavane-harmonic-cycle-lengths). Complete multipartite graphs, graphs with a small vertex cover, and k ≥ 4 with n ≤ 2k + 4: https://github.com/wyattfleetcontrols/harmonic-cycle-lengths.
 * J. Lopez, https://erdosproblemaday.com/submission/jnef9s: uniqueness and a gap for k = 2.
 * ToskElCalcetin, https://erdosproblemaday.com/submission/ngdag9: s(G) grows linearly with the girth if e ≥ αn with a fixed α > 1; the constants are far from what is needed here.

**Theorem 1.** Let G be a graph with n ≥ 6 vertices, at least 3n − 9 edges and s(G) ≤ 5/12, such that every set of m vertices with 6 ≤ m < n spans at most 3m − 10 edges. Then the girth of G is 3, 4, 6, 8, 10 or 12.

**Corollary 2.** Let G be a graph with n ≥ 6 vertices and at least 3n − 9 edges that has no cycle of length 3, 4, 6, 8, 10 or 12. Then s(G) > 5/12. In particular this holds if the girth is at least 13.

*Proof.* Otherwise take a counterexample to the corollary with the least number of vertices. If a set of m vertices, 6 ≤ m < n, spans at least 3m − 9 edges, then the subgraph spanned by it has none of the six lengths and s ≤ s(G) ≤ 5/12, so it is a smaller counterexample. So Theorem 1 applies, and G has a cycle of one of the six lengths. ∎

**Corollary 3.** A counterexample to (∗) with the least number of vertices has girth 3, 4, 6, 8, 10 or 12, and by [P] girth 8, 10 or 12.

*Proof.* If a set of m vertices, 6 ≤ m < n, spans at least 3m − 9 edges, then the subgraph spanned by it has s ≤ s(G) < 5/12, so it is a smaller counterexample. Apply Theorem 1. ∎

So for k = 3 and every n the girths 7, 9, 11, 13, 14, 15 and 16 are settled here, the girths 5 and ≥ 17 are proved again without the theorems of [P], and the girths 8, 10 and 12 stay open. (∗) is not proved for all n.

Theorem 1 is proved by a reduction by hand to a finite number of inequalities (Sections 2 to 5) and a computer verification of these inequalities (Section 6). Theorem 1, Corollary 2 and the first half of Corollary 3 do not use the theorems of [P]; the methods of Sections 3 to 5 are largely those of [P]. The second half of Corollary 3 uses the theorem of [P] for girth 3 to 6, which is itself partly a computer proof; we have not checked that proof.

Conventions: graphs are finite and simple; log is the natural logarithm; x^+ = max(0, x).

## 2. Reductions and notation

Let G be as in Theorem 1, let γ be its girth (G has a cycle, since 3n − 9 > n − 1 for n ≥ 5) and suppose γ ∉ {3, 4, 6, 8, 10, 12}. So γ ≥ 5. Fix a cycle of length γ. It has at most n ≤ 3n − 9 edges. Delete edges outside this cycle until e(G) = 3n − 9. This keeps the hypotheses and the girth, and it creates no cycle. Write C for the set of the cycle lengths of G. We look for a contradiction.

**(2.1)** Every set U of vertices with 6 ≤ |U| < n spans at most 3|U| − 10 edges, by hypothesis. A set with |U| ≤ 5 spans at most |U| edges, because the girth is at least 5.

**(2.2)** The minimum degree is at least 4: n ≥ 7, since 3·6 − 9 = 9 edges on 6 vertices force a cycle of length at most 4; and removing a vertex v leaves at most 3(n − 1) − 10 edges, so deg v ≥ (3n − 9) − (3n − 13) = 4.

A *state* consists of an integer g, a pair of disjoint finite sets (P, Q) of integers ≥ g, and possibly an interval [u, v], called the *block*. It is assumed that G has no cycle shorter than g, that P ⊆ C, that Q ∩ C = ∅, and, if there is a block, that at least one integer in [u, v] ∖ (P ∪ Q) belongs to C. The integers ≥ g outside P ∪ Q are *undecided*. N denotes a number larger than v such that every c ≥ N is undecided.

*The budget.* Put ρ_0 = 5/12 − Σ_{c∈P} 1/c. The undecided lengths that belong to C have reciprocal sum at most ρ_0. In particular ρ_0 ≥ 0, and an undecided c with 1/c > ρ_0 is not in C. Without a block let ρ = ρ_0. If there is a block, first move its undecided c with 1/c > ρ_0 to Q. If no undecided length is left in the block, the state is impossible; if one is left, it belongs to C, we move it to P and remove the block. Otherwise let v′ be the largest undecided length in the block and put ρ = ρ_0 − 1/v′. We choose one undecided length c_0 ∈ C in the block; it is called the length *set aside*. The other undecided lengths in C have reciprocal sum at most ρ_0 − 1/c_0 ≤ ρ. So ρ ≥ 0, and an undecided c outside the block with 1/c > ρ is not in C; we move it to Q. (An undecided c in the block with 1/c > ρ can only occur as c_0.)

For each girth γ ∈ {5, 7, 9, 11, 13, 14, …, 20} the proof is a binary tree of states with g = γ and the root P = {γ}, Q = ∅. For all girths γ ≥ 21 together there is one state, g = 21 and P = Q = ∅. An inner node without block either chooses an undecided c and has the two children c ∈ P and c ∈ Q, or it chooses an interval [u, v] and has the two children "[u, v] is a block" and "all undecided lengths in [u, v] are in Q". An inner node with the block [u, v] chooses a number m, u ≤ m < v, and has the children with the block [u, m], and with the block [m + 1, v] and all undecided lengths of [u, m] in Q. In each case one of the two children describes G. Every leaf is refuted by the *walk test* (Section 3; only for states without block), by the *tag test* (Sections 4, 5), or because ρ_0 < 0 or ρ < 0 or the block is empty. The trees are finite and are given as certificates (Section 6).

## 3. The walk test

This section uses only: G is finite, has minimum degree at least 4 and no cycle shorter than g, and C is compatible with the state, which has no block.

The method is that of [P], Sections 7 and 8. New are Lemma 2(a), Lemma 3(a), (3.6), the form of Lemma 2(b), (3.5), the recursion of 3.2 and the offsets E_1, E_2, E_3.

### 3.1 The numbers M_h

A *start* is a pair (x, A), where x is a vertex and A is the set of all edges at x or all but one of them. So r = |A| ≥ 3. The walk from (x, A) chooses its first edge uniformly in A and at every later vertex v chooses uniformly one of the deg v − 1 ≥ 3 edges different from the one just used. Let p_h(x, A; y) be the probability that its first h steps form a path (no repeated vertex) that ends at y, let M_h be the maximum of p_h over all starts and all y, and M_0 = 1. For h ≥ 1 put f(h) = min(M_h, (2/3) M_{h−1}).

If a path x = v_0, …, v_h is followed by this walk, then from any inner vertex v_i the rest is a walk from the start (v_i, all edges but v_{i−1}v_i). This gives

**(3.1)** M_h ≤ M_{h−1}. (Condition on the first step.)

Fix h and a triple (x, A; y) with p_h = M_h =: W > 0. Draw two paths P, P′ of length h from x to y independently, each with the conditional distribution (probability of the path divided by W). Put R = M_{h−1}/(3W); by (3.1) R ≥ 1/3.

**(3.2)** A given first edge has probability at most 3R/r. A given last edge has probability at most R. For the first edge this is (1/r)·M_{h−1}/W. For a last edge (v, y) the first h − 1 steps end at v and the last step has probability at most 1/3.

**(3.3)** Let u be a vertex and 1 ≤ i ≤ h − 1. The probability that P′ has u as its i-th vertex is at most M_i M_{h−i}/W, and the probability that this happens and that the first edge of P′ is different from a given edge of A is at most min(M_i, (1 − 1/r) M_{i−1})·M_{h−i}/W. The second factor bounds the part from u to y; in the second statement we condition on the first step, for which at most r − 1 choices remain. (If the given edge is not in A there is nothing to exclude, but we only use edges of A.)

**Lemma 1 (short lengths).** If h < g and 2h ∉ C then M_h ≤ M_{h−1}/3.

*Proof.* Consider the pairs (first edge, last edge) of the paths of length h from (x, A) to y. If two of these paths differ in both, then Lemma 3 below gives a cycle of length at most h < g or of length 2h, a contradiction. So any two pairs agree in one coordinate, and then all of them agree in the same coordinate. In the first case W ≤ M_{h−1}/r, in the second W ≤ M_{h−1}/3. ∎

**Lemma 2 (disagreement).** Let e = 3R − 1 ≥ 0 and η = (3/2)(1 − 1/r) ≥ 1.
(a) The first edges of P and P′ differ with probability at least η·D_1(R), where D_1(R) = (2/3)(1 − e²) for R ≤ 1/2 and D_1(R) = 2R(1 − R) for 1/2 ≤ R < 1.
(b) If R ≤ 1/2, the first edges differ and the last edges differ with probability at least η·D_2(R), where D_2(R) = (4/9)(1 − (5/2)e²).
Both D_1 and D_2 are nonincreasing in R.

*Proof.* Let x_i (i = 1..r) be the probabilities of the first edges and δ = 3R/r − 1/r = e/r. The deviations x_i − 1/r have sum 0 and are at most δ, so the sum of their squares is at most (r − 1)δ² + ((r − 1)δ)² = r(r − 1)δ² (a convex function on the simplex {d_i ≤ δ, Σ d_i = 0} is largest at a vertex). Hence Σx_i² ≤ 1/r + (r − 1)e²/r and 1 − Σx_i² ≥ (1 − 1/r)(1 − e²), which is η·(2/3)(1 − e²). For R > 1/2 and r = 3 a vector with entries ≤ R and sum 1 has Σx_i² ≤ R² + (1 − R)², which gives 2R(1 − R). For R > 1/2 and r ≥ 4 use Σx_i² ≤ max x_i ≤ νR with ν = 3/r ≤ 3/4: we need 1 − νR ≥ (3 − ν)R(1 − R). Both sides are affine in ν; at ν = 0 the inequality is 1 ≥ 3R(1 − R), and at ν = 3/4 the difference is (1 − 3R/2)² ≥ 0.
(b) Let p_{ij} be the probability of first edge i and last edge j, and y_j the probability of last edge j. Both differ with probability 1 − Σx_i² − Σy_j² + Σp_{ij}². There are exactly r rows, so Σ_i p_{ij}² ≥ y_j²/r. As y_j ≤ R ≤ 1/2, 1/3 ≤ R, the sum Σy_j² is at most 2R² + (1 − 2R)² = 1/3 + 2e²/3. Therefore the probability is at least (1 − 1/r)(1 − e²) − (1 − 1/r)(1/3 + 2e²/3) = (1 − 1/r)(2/3)(1 − (5/2)e²) = η·D_2(R). Monotonicity is clear; at R = 1/2 the two formulas for D_1 agree. ∎

**Lemma 3 (meetings).** Assume 2h ∉ C.
(a) If the first edges of P and P′ differ, there are 1 ≤ t ≤ j ≤ h − 1 and a vertex u that is the t-th vertex of one of the paths and the j-th vertex of the other, such that the two initial pieces up to u form a cycle; so t + j ∈ C. The initial piece of length t meets the other path only in x and u. If t < j then (h − t) + (h − j) ≥ g.
(b) If the first edges differ and the last edges differ, there are 1 ≤ t ≤ m ≤ h/2 and an inner common vertex u which has distance t along one path from an end z ∈ {x, y} and distance m along the other path from an end z′, such that either z = z′ and t + m ∈ C, or z ≠ z′ and h − m + t ∈ C. The piece of length t meets the other path only in its two ends.

*Proof.* (a) Among the common vertices different from x (y is one) choose u such that the smaller of its two positions is as small as possible, and let t ≤ j be its positions. An inner vertex of the piece of length t is not on the other path, by the choice of u. So the two initial pieces have only x and u in common and, as the first edges differ, they form a cycle of length t + j. If u = y then t = j = h and 2h ∈ C. So j ≤ h − 1. If t < j, the two final pieces from u to y have the different lengths h − t and h − j, so their union contains a cycle, and it has at most (h − t) + (h − j) edges.
(b) If there is no inner common vertex, the union is a cycle of length 2h. Otherwise choose the inner common vertex, the path and the end z such that the distance t from u to z along that path is as small as possible. This piece has no inner vertex on the other path. Let m ≤ h/2 be the distance from u to the nearer end z′ on the other path; m ≥ t. Join the piece with the piece of the other path from u to z. Its length is m if z = z′ and h − m otherwise. As the end edges at z differ, the union is a cycle. ∎

Let d be the distance of x and y.

**(3.4)** If there is a path of length s < g from x to y, then s = d, or s ≥ g − d (two different paths between the same ends contain a cycle with at most s + d edges). In particular s ≥ d.

**(3.5) (product bound)** In the situation of Lemma 3 let u be a common vertex and suppose that a piece α of one path from an end to u, and a piece β′ of the other path from u to the other end, have only u in common. Then αβ′ is a path from x to y of some length s. If a and b are the lengths of the two remaining pieces, one of which starts at x and one of which ends at y, the event has probability at most M_s M_a M_b/W², and if the first edges are assumed different then the factor belonging to the remaining piece that starts at x, of length b say, can be replaced by min(M_b, (1 − 1/r)M_{b−1}). *Proof.* Write the probability of P times that of P′ as the product of the probability of αβ′ (as an initial part of the walk from (x, A)), of the walk from u that continues along the remaining piece to y, and of the walk from (x, A) along the remaining piece to u: the factor 1/(deg u − 1) occurs twice on both sides and 1/r occurs twice on both sides. Sum over the remaining pieces for fixed αβ′ (u is determined by αβ′ and the lengths), then over αβ′. ∎

### 3.2 The finite recursion

Let h ≥ g, 2h ∉ C, and suppose W > θ M_{h−1} for some θ ∈ [1/3, 1]. By Lemma 3 every pair with different first edges falls into a class (t, j) with c = t + j ∈ C. For t < j there are two orders, for t = j there is one. By (3.3), applied to either path, and by (3.5) with s = t + h − j, a = h − t, b = j, the class (t, j) has probability at most η times

  B(t, j) = 2·min{ f(j)M_{h−j}, f(t)M_{h−t}, M_{t+h−j}M_{h−t}f(j)/W }/W for t < j,  B(t, t) = f(t)M_{h−t}/W,

because min(M_b, (1 − 1/r)M_{b−1}) ≤ η f(b). The classes with t < j and 2h − t − j < g are empty, and so are those with t < j for which s = t + h − j < g contradicts (3.4). With Lemma 2(a) the factor η cancels:

**(3.6)** D_1(R) ≤ Σ_{c∈C} w(c), w(c) = Σ_{t≤j≤h−1, t+j=c} B(t, j), for the value d of the distance of x and y.

In the same way Lemma 2(b) and Lemma 3(b) give, if R ≤ 1/2,

**(3.7)** D_2(R) ≤ Σ_{c∈C} w′(c), where a class (t, m) contributes to c = t + m at most μ·(f(m)M_{h−m} + M_m f(h−m))/W and to c = h − m + t at most μ·(min{f(m)M_{h−m}, M_{t+m}M_{h−m}f(h−t)/W} + min{M_m f(h−m), M_{t+m}M_{h−t}f(h−m)/W})/W, with μ = 2 for t < m and μ = 1 for t = m; the second kind needs (3.4) for s = t + m, and if m = h/2 only the first kind is counted (both kinds are then the same event), with the smaller of the two terms if also t = m.

(The two terms are the two ends z′: if u has distance m from x on the varying path, its initial piece has length m; if it has distance m from y, its initial piece has length h − m.)

The right-hand sides are decreasing in W and D_1, D_2 are nondecreasing in W. The lengths c ∈ C are in P or undecided, and the undecided ones have reciprocal sum at most ρ, so for every π ≥ 0

**(3.8)** Σ_{c∈C} w(c) ≤ Σ_{c∈P} w(c) + ρπ + Σ_{c undecided} max(0, w(c) − π/c).

If for W = θM_{h−1} and for each possible d (all d > ⌊g/2⌋ + 1 give no more classes than d = ⌊g/2⌋ + 1) the right-hand side of (3.8) is smaller than D_1(R), or the corresponding statement holds for (3.7), then M_h ≤ θM_{h−1}. If 2h is in P or undecided we use M_h ≤ M_{h−1}. In this way upper bounds for M_1, …, M_{h_0−1} are computed, for some h_0 ≤ (N + 1)/2. From now on M_h (h < h_0) and f(h) (h < h_0) denote these upper bounds; μ = M_{h_0−1}.

### 3.3 All large h

Parameters: h_0 ≥ 4 with 2h_0 ≤ N + 1, real numbers T ≥ h_0 and B > T, exponents 2 ≤ a_1 ≤ a_2 with a_2 > 2, a truncation index m_1 ≥ h_0, and finite sets E_1 ⊂ {0, …, 29}, E_2, E_3 ⊂ {1, …, 29} of *excluded offsets*.

Call i ≥ h_0 *bad* if 2i ∈ C, or one of the following numbers is ≥ N and lies in C: i − e with e ∈ E_1, i + e with e ∈ E_3, 2i − 2k with k ∈ E_2. The other i are *good*. For h ≥ h_0 put

  p_h = Π (1 − 1/i) over the bad i with h_0 ≤ i ≤ h,  U_h = h·p_h.

**(3.9)** p_h ≥ p := Π_{c∈P even, c≥2h_0} (1 − 2/c) · exp(−ρ·ω·h_0/(h_0 − 1)), where ω = 2 + 2|E_2| + |E_1| + Σ_{e∈E_3} N/(N − e).
Indeed −log(1 − 1/i) ≤ 1/(i − 1) ≤ (1/i)·h_0/(h_0 − 1), and the numbers 1/i of the bad i which are not c/2 for some c ∈ P are at most 2/c, 1/c, (1/c)·N/(N − e), 2/c for i = c/2, i = c + e, i = c − e, i = c/2 + k, with an undecided c ∈ C.

U is nondecreasing, U_h = U_{h−1} for bad h, U_h − U_{h−1} = p_{h−1} ≤ 1 for good h, and U_m ≥ (m/h)U_h for m ≤ h, because p is nonincreasing.

Let Φ(U) = 1 for U ≤ T, Φ(U) = (T/U)^{a_1} for T ≤ U ≤ B, Φ(U) = (T/B)^{a_1}(B/U)^{a_2} for U ≥ B. Let z > 1 and

  F_h = μ·Φ(U_h)·z^{−(U_h − T)^+} (h ≥ h_0), F_h = M_h (h < h_0). Note F_{h_0} = μ = F_{h_0−1}.

**Claim.** M_h ≤ F_h for all h ≥ h_0.

This is clear, by induction and (3.1), if h is bad or if U_h ≤ T; in particular for all h ≤ T. Let h > T be good with U_h > T, let M_k ≤ F_k for all k < h, and suppose W = M_h > F_h. Write y = U_h/h, so max(p, T/h) ≤ y ≤ 1. For a range y_1 ≤ y ≤ y_2 and a range h_1 ≤ h ≤ h_2 we have for all 1 ≤ m ≤ h/2:

**(3.10)** M_m ≤ μΦ(y_1 m) z^{−(y_1 m − T)^+} for m ≥ h_0 (U_m ≥ ym; F decreases in U).

**(3.11)** If h − m ≥ h_0 then M_{h−m}/W ≤ F_{h−m}/F_h ≤ r_T^{a_1} r_B^{a_2−a_1} z^{min(m, (y_2h_2 − T)^+)}, where r_X = max{1, min{ y_2h_2/X, (X + m)/X, h_1/(h_1 − m), 1/(1 − m/L) }}, L = max(T, y_1h_1), the last term only for L > m, and h_1/(h_1 − m) replaced by 2 if 2m > h_1. Indeed 1/Φ(U) = max(1, U/T)^{a_1}·max(1, U/B)^{a_2−a_1}, and with U = U_h, U′ = U_{h−m} we have U′ ≥ max(U − m, U(h − m)/h), so max(U, X)/max(U′, X) is at most each of the listed numbers or equal to 1. If h − m < h_0 then M_{h−m}/W ≤ M_{h−m}/(μΦ(y_2h_2) z^{−(y_2h_2−T)}) for y_2h_2 ≥ T.

**(3.12)** For m ≥ h_0: f(m) ≤ λ·F_m with λ = min(1, (2/3) z max{(1 + 1/T)^{a_1}, (1 + 1/(B − 1))^{a_2}}), because f(m) ≤ min(M_m, (2/3)M_{m−1}) ≤ min(F_m, (2/3)F_{m−1}) and F_{m−1}/F_m is at most z times the maximum; so f(m) ≤ λ·(bound (3.10)), and in the same way f(h − m)/W ≤ λ·(bound (3.11)) for h − m ≥ h_0. Indeed U_m ≤ U_{m−1} + 1; if U_{m−1} ≤ B − 1 only the first factor of 1/Φ matters and max(U_m, T)/max(U_{m−1}, T) ≤ 1 + 1/T, and otherwise the quotient F_{m−1}/F_m is at most z(U_m/U_{m−1})^{a_2}. (For m = h_0 the quotient is 1.)

Now R ≤ (upper bound of M_{h−1}/W)/3, and we apply Lemma 2 and Lemma 3 as in Section 3.2.

*First edges different.* Split the classes (t, j) of Lemma 3(a) as follows; k = h − j, k′ = h − t.
 – j ≤ h/2: c = t + j; probability ≤ η·(2 or 1)·n_j with n_m = f(m)M_{h−m}/W.
 – t ≤ h/2 < j: c = h − k + t; probability ≤ η·2·min{q_k, n_t, M_{t+k}M_{h−t}f(h − k)/W²}, q_m = M_m f(h − m)/W, with (3.4) for s = t + k.
 – t > h/2: c = 2h − k − k′, k ≤ k′ < h/2; probability ≤ η·(2 or 1)·q_{k′}; for k < k′ only k + k′ ≥ g is possible.
*First and last edges different.* The classes of (3.7), with c = t + m and c = h − (m − t).

All classes in which the larger of the indices (j; t, k; k′; or m) exceeds m_1 have together probability at most η·Σ_{m>m_1} 4m(n_m + q_m), in both cases, and

**(3.13)** Σ_{m>m_1} 4m(n_m + q_m) ≤ 8λμ 2^{a_2} z^T { X(X + 1)/2 [only if X > m_1] + Φ(B)(B/y_1)^{a_2} X^{2−a_2}/(a_2 − 2) }, X = max(m_1, ⌈B/y_1⌉).
Indeed n_m + q_m ≤ 2λF_mF_{h−m}/F_h. From U_h ≤ U_m + U_{h−m} (p is nonincreasing) the exponents of z add up to at most T, Φ(U_{h−m})/Φ(U_h) ≤ 2^{a_2} because U_{h−m} ≥ U_h/2, and Φ(U_m) ≤ Φ(y_1m), which is ≤ 1 and equals Φ(B)(B/(y_1m))^{a_2} for m ≥ B/y_1. Sum m^{1−a_2} by an integral.

Since h is good, 2h ∉ C, and the numbers h − e (e ∈ E_1), h + e (e ∈ E_3), 2h − 2k (k ∈ E_2) which are ≥ N are not in C. The remaining cycle lengths are in P or undecided, and the undecided ones are paid from the budget ρ as in (3.8). For a whole range h_1 ≤ h ≤ h_2 the length c = h − e varies in a window; it is charged unconditionally if the window meets P, and otherwise with the cost 1/(h_2 − e) if the window contains an undecided length that is not excluded; the charge for t + j = c is added with its maximum over the window. For h ≥ h_1 without upper bound (last step, h_1 ≥ 8N, 4B, 2m_1, N + 400) every class with c = h − e or c = 2h − u is charged unconditionally, except for the excluded offsets, and only the classes with c = t + j ≤ 2m_1 use the budget.

The ranges of h cover all integers h > T, and for each of them the ranges of y cover [max(p, T/h_2), 1], in the last (unbounded) step [p, 1]. If for every range of h and of y the resulting total is smaller than D_1 for each value of d, or smaller than D_2 for each value of d, the Claim follows.

### 3.4 The contradiction

Let S_n be the probability that the walk from a fixed vertex with all edges allowed has no repeated vertex up to step n.

**(3.14)** S_{n−1} − S_n ≤ Σ_{a∈C, a≤n} S_{n−a} M_{a−1}.
If the first repetition occurs at step n, v_n = v_{n−a}, then v_{n−a}, …, v_n is a cycle, a ∈ C. Given the path up to v_{n−a}, the walk goes on from a start at v_{n−a}; condition on its first step to v_{n−a+1}; the next a − 1 steps are a path from v_{n−a+1} to v_{n−a}, for which the probability is at most M_{a−1}.

Suppose 0 < ε < 1 and Σ_{a∈C} M_{a−1}(1 − ε)^{−(a−1)} < ε. Then S_n > (1 − ε)S_{n−1} > 0 for all n by induction, so the finite graph has arbitrarily long paths, which is absurd. The sum is at most Σ_{a∈P} M_{a−1}(1 − ε)^{−(a−1)} + ρ·max_{a undecided} aM_{a−1}(1 − ε)^{−(a−1)}. If z^p(1 − ε) ≥ 1, then for a − 1 ≥ h_0

**(3.15)** aM_{a−1}(1 − ε)^{−(a−1)} ≤ (T/p + 1)μ(1 − ε)^{−T/p};
for x = a − 1 ≤ T/p use M_x ≤ μ, and for x ≥ T/p the bound (x + 1)μ(T/(px))^{a_1} z^{T−px}(1 − ε)^{−x} is nonincreasing in x (Φ(U) ≤ (T/U)^{a_1}, as a_2 ≥ a_1 ≥ 1).

**Walk test.** The state is refuted if ε, z, and the other parameters satisfy the inequalities of 3.3 and 3.4.

## 4. The tag test

This section uses (2.1), e(G) = 3n − 9 and g ≥ 5. States with a block are allowed. Let z be a rational number with 1 < z < 3 and z^{⌊g/2⌋} ≥ 3. The method (oriented breadth-first tree, tags, cutting an edge from either end, joint payment for the first lengths) is the method of Psykovsky [P] for the case k = 2; we need it with out-degree 3 and give the proofs.

**4.1 Orientation and growth.** Let r_0 = ⌊g/2⌋ and fix a vertex x_0 (the root). There are at least 9 vertices at distance exactly r_0 from x_0: for odd g, the paths of length r_0 from x_0 have different ends (two of them would give a cycle of length ≤ g − 1), and there are at least 4·3^{r_0−1} of them; for even g take the paths of length r_0 with a fixed first edge; two with the same end would give a cycle with at most 2(r_0 − 1) edges, and there are at least 3^{r_0−1} ≥ 9 of them; the distance of such an end from x_0 is r_0, since a shorter way would give a cycle of length < 2r_0. Choose a set Z of 9 such vertices.
The edges of G can be oriented such that the 9 vertices of Z have out-degree at most 2 and all others at most 3. By Hall's theorem this holds if every vertex set U spans at most 3|U| − |U ∩ Z| edges; for |U| ≤ 5 this follows from e(U) ≤ |U|, for 6 ≤ |U| < n from (2.1), and for U = V(G) it is the equality 3n − 9 = 3n − 9. In particular all out-degrees are exactly 2 on Z and 3 elsewhere.
Let 𝒯 be a breadth-first tree of the directed graph from x_0, spanning the set V_0 of the vertices that can be reached; dep(v) is the depth. Every arc that starts in V_0 ends in V_0. Such an arc outside 𝒯 is a *tag*. Give the vertex v the weight z^{−dep(v)} and a tag the weight of its source. Let W be the total weight of V_0 ∖ {x_0}; W > 0.

**(4.1)** The total weight of the tags is at least (3 − z)W.
The arcs that start in V_0 have total weight at least 3(1 + W) − 9z^{−r_0} ≥ 3W, since the vertices of Z have depth at least r_0. The tree arc into v has weight z·z^{−dep(v)}, so the tree arcs have total weight zW. ∎

A tag from x to y closes with 𝒯 a cycle; its length a is the *length* of the tag, a ∈ C. Let A_x and A_y be the distances in 𝒯 from x and y to their lowest common ancestor. Then A_x + A_y = a − 1, and dep(y) ≤ dep(x) + 1 gives A_y ≤ A_x + 1. Let L_a be the total weight of the tags of length a, and b(a) the number of even elements of C smaller than 2a.

**(4.2)** Two different tags of length a whose tree paths use the same tree edge e = w′w (w′ the parent of w) give a cycle of length 2(a − 1 − p − q), where p and q are the numbers of common edges of the two paths from w to the ends below w, and of the two paths from w′ to the other ends. Indeed the two tags and the remaining parts of the paths form a cycle: the parts on the side of w meet only in one vertex, the same holds on the other side, and not both ends agree. Its length is 2 + (a − 2 − p − q)·2. So a − 1 − p − q has at most b(a) values.

**Lemma 4 (one end).** L_a ≤ W·K_1(a), K_1(a)^{−1} = Σ_{0≤i≤(a−3)/2} z^i 3^{−min(b(a), i+1)}.
*Proof.* A_x ≥ (a − 2)/2, so for 0 ≤ i ≤ (a − 3)/2 the vertex x_i which is i steps above the source x in 𝒯 is strictly below the lowest common ancestor. Fix a vertex w ≠ x_0 and consider the tags of length a which have w as x_i for some i in this range. Describe such a tag by the word of length i + 1 formed by the arcs of the tree path from w to x and the tag itself, each given as one of the at most 3 arcs that leave the vertex reached. No word is a proper initial part of another one, because tags are not tree arcs. In the tree of these words let a branching occur after p letters, and let q be the number of common first edges of all paths from w′ to the targets of the tags whose words pass through this branching. There are two such tags, in different branches, whose target paths have exactly q common edges: otherwise any two tags of different branches share q + 1 edges, and then all do. By (4.2) a − 1 − p − q belongs to a set of b(a) numbers. Along a word, p strictly increases from one branching to the next and q does not decrease. So a word meets at most min(b(a), i + 1) branchings, and Kraft's inequality gives Σ 3^{−min(b(a), i+1)} ≤ 1, the sum over the tags at w. Multiply by the weight of w, which is z^i times the weight of the tag, and sum over w. ∎

**Lemma 5 (two ends).** Let σ = ⌊a/2⌋, A_0 = ⌊(a − 1)/2⌋ and 1 ≤ ω < σ with 2ω + 2 < g. Let H(r) = Σ z^i over σ − ω ≤ i ≤ σ, i < r. Then L_a ≤ W·3^{b(a)}/D with D = min{ H(σ + 1), H(A_0) + z^{2A_0−a+1}H(a − 1 − A_0) }.
*Proof.* A tag is counted at the tree edge w′w if one of its ends is i steps below w (i = 0 for the end w itself), σ − ω ≤ i ≤ σ, and the edge lies on its tree path. We show that at most 3^{b(a)} tags are counted at an edge. For a set of at least two of them let p and q be the numbers of common first edges of all paths from w to the lower ends and of all paths from w′ to the other ends. If one of the lower paths has length p and one of the other paths has length q, take these two tags. If it is one tag then p + q = a − 2, so all tags of the set have the same two ends, which is impossible. If they are two tags, their paths have exactly p and q common edges. The lower path of the second tag has length ≤ σ, so q ≥ a − 2 − σ, and p ≥ σ − ω; the cycle in (4.2) has length 2(a − 1 − p − q) ≤ 2 + 2ω < g, a contradiction. So on one of the two sides every path of the set continues after the common part, in at least 2 and at most 3 directions (a vertex has at most 3 children, and a path that leaves a vertex of 𝒯 upwards or arrives from a child has at most 3 ways to continue). Split the set accordingly into classes. As in Lemma 4 there are two tags of different classes whose paths have exactly p and exactly q common edges, so a − 1 − p − q takes one of b(a) values. In a class with at least two tags the corresponding number p + q is larger, and the class is split again. So there are at most b(a) successive splittings and at most 3^{b(a)} tags. The weight of the lower vertex w of the edge is z^i times the weight of the tag on the source side, and z^{A_x−A_y+i} times on the target side. So a tag collects at least H(A_x) + z^{A_x−A_y}H(A_y) times its weight. If A_x ≥ σ + 1 this is ≥ H(σ + 1). Otherwise A_x = A_0, or a is even and A_x = A_0 + 1; in the second case the sum is z times the sum of the first case. ∎

**Lemma 6 (joint payment).** Let β ≥ 0 be such that every connected subgraph of G which is the union of a tree and of further edges whose fundamental cycles in this tree have lengths ≤ a_0 has at most β(v − 1) such further edges, v its number of vertices. If β(1 − 1/z) < 1 then Σ_{a≤a_0} L_a ≤ βW/(1 − β(1 − 1/z)).
*Proof.* Let b_i be the number of tags of length ≤ a_0 with source at depth i and v_i the number of vertices of depth i. The part of 𝒯 up to depth i, together with the tree arcs into the targets at depth i + 1 of the tags with source at depth i, is a tree with at most v_1 + … + v_i + b_i edges; adding the tags with source at depth ≤ i gives b_0 + … + b_i ≤ β(v_1 + … + v_i + b_i). Multiply by (1 − 1/z)z^{−i} and sum over all i ≥ 0: Σ_i b_i z^{−i} ≤ β(W + (1 − 1/z)Σ_i b_i z^{−i}). ∎

**Tag test.** Let a_0 be the j-th element of P, or let j = 0 and a_0 = 0. Let β be as in Lemma 6 for a_0 (if j > 0). If

**(4.3)** β/(1 − β(1 − 1/z)) [only if j > 0] + Σ_{a∈P, a>a_0} κ(a) + max{κ(a) : a > a_0 undecided in the block} [only if there is a block] + ρ·sup{aK_1(a) : a > a_0 undecided, 1/a ≤ ρ} < 3 − z,

with κ(a) = min(K_1(a), 3^{b(a)}/D(a)), then the state is refuted. Indeed the tags of length ≤ a_0 are paid by the first term. The tags of the other lengths a ∈ C are paid by κ(a) for a ∈ P and for the length set aside, and by L_a = (aL_a)/a for the remaining undecided a, whose reciprocal sum is at most ρ. So the left side times W bounds the weight of all tags, in contradiction to (4.1).

For b(a) we use the upper bound #{c ∈ P even, c < 2a} + (1 if the block contains an undecided even length below 2a) + (largest number of undecided even lengths below 2a with reciprocal sum ≤ ρ), where the last number is attained by the largest ones. For the supremum over all large a: if k even undecided lengths below 2a have reciprocal sum at most ρ, then ρ ≥ k²/Σc ≥ k/(2a − k − 1), so k ≤ 2aq with q = ρ/(1 + ρ), and b(a) ≤ b_P + 2aq, b_P the number of even elements of P, plus 1 if there is a block with an even undecided length. The term i = ⌊(a − 3)/2⌋ ≥ (a − 4)/2 of Lemma 4 gives

**(4.4)** aK_1(a) ≤ a·3^{b_P+2aq}·z^{2−a/2},
which decreases for a ≥ 1/ξ, where ξ = (log z)/2 − 2q log 3, if ξ > 0. So only finitely many a have to be looked at one by one.

## 5. The number β

Lemma 7 is Lemma 4.2 of [P]; Lemma 8 is the additional test of [P] at girth 12 (Section 4.1); the table of 5.2 extends Section 4.2 of [P] by (C3), (C4) and repeated representatives.

Let 𝒯 be a tree in G and K the union of 𝒯 and some edges ("chords") whose fundamental cycles in 𝒯 have lengths ≤ a_0. All cycle lengths of K are in C. We first show that they lie in an explicit finite set P_1, and then bound the number of chords.

### 5.1 The circumference

Let m ≥ a_0, and let A be the set of all elements of C that are ≤ m. Suppose K has a cycle longer than m. Take one, 𝒵, with the least number of chords, and let H > m be its length. *Every cycle ≠ 𝒵 in 𝒯 ∪ 𝒵 has length ≤ m, so its length is in A*: its chords are among those of 𝒵; if it had the same chords, the symmetric difference would be a nonempty even subgraph of the tree 𝒯; so it has fewer chords.

A *jump* is a path in 𝒯 with two different ends on 𝒵, no inner vertex on 𝒵 and no edge of 𝒵. If a jump of length s joins two vertices of 𝒵 at distance w along one of the arcs, then both arcs contain a chord (otherwise 𝒯 has a cycle) and the jump closes with the arcs cycles of lengths w + s, H − w + s ∈ A.

Let 𝒟 be the fundamental cycle of a chord on 𝒵. It is not 𝒵, since |𝒟| ≤ a_0 ≤ m. The parts of 𝒟 outside 𝒵 are jumps, and there is at least one.

**Lemma 7.** At least one of the following holds.
(i) H = x + y − 2t with x, y ∈ A, x ≤ a_0, t ≥ 1.
(ii) There are x, y, r ∈ A with H = x + y − r and integers s, t ≥ 1 with H + 2s − x ∈ A, H + 2t − y ∈ A and s + t < min(r, a_0).
*Proof.* Suppose first that any two jumps of 𝒟 cross, i.e. their ends are four different vertices that alternate on 𝒵. Then the 2ℓ ends of the ℓ jumps are different, and each jump joins opposite ones in the cyclic order. 𝒟 contains every second one of the 2ℓ arcs between them. The rotation by one position maps the jumps to the jumps and these arcs to the others, so the other arcs together with the jumps also form a cycle. It is not 𝒵. If t is the total length of the jumps, the two lengths x = |𝒟| and y satisfy x + y = H + 2t. This is (i).
Otherwise two jumps of 𝒟, of lengths s and t, do not cross; they may have one common end, but not two, because 𝒯 is a tree. Then there are arcs α, β of 𝒵 between the ends of the first and of the second jump, without common inner points, which do not cover 𝒵. Replace α by the first jump, or β by the second, or both. This gives three cycles, of lengths x, y and r = x + y − H; none is 𝒵, so x, y, r ∈ A. The other arcs give H + 2s − x and H + 2t − y. The third cycle contains both jumps and an edge of 𝒵, so r > s + t; 𝒟 contains both jumps and an edge of 𝒵, so a_0 ≥ |𝒟| > s + t. ∎

**Lemma 8.** Suppose H > m + a_0 − 2. Then there are integers d, s ≥ 1 with 2d ≤ H, d + s ∈ A, H − d + s ∈ A, and a sequence 0 = l_0 < l_1 < … < l_k < l_{k+1} = d (k ≥ 0) with l_{i+1} − l_i ≤ a_0 − 2, and for 1 ≤ i ≤ k integers w_i, t_i ≥ 1 with d ≤ w_i ≤ H − d, d < l_i + w_i < H, such that
 (1) w_i + t_i, H − w_i + t_i, 2l_i + w_i − d + s + t_i, H − 2l_i − w_i + d + s + t_i ∈ A;
 (2) for 1 ≤ i < k, with r_i = l_i + w_i and y = l_{i+1} − l_i + |r_{i+1} − r_i| + t_i + t_{i+1}: y ∈ A, and if r_i < r_{i+1} also H + 2(t_i + t_{i+1}) − y ∈ A.
*Proof.* (i) of Lemma 7 is impossible, as x + y − 2t ≤ a_0 + m − 2. In particular every 𝒟 contains at least two jumps (one jump alone gives (i)). Choose a jump J whose ends have the smallest distance d along 𝒵, let s be its length and number the vertices of 𝒵 by 0, …, H − 1 such that J joins 0 and d. Call the ends of jumps *attachments*. Consider the components of 𝒯 after deleting the edges of 𝒵 and splitting it at the vertices of 𝒵: two attachments of the same component are joined by a jump, so their distance is at least d. Hence an attachment l with 0 < l < d does not belong to the component of J, and the other end l + w of a jump from l satisfies d ≤ w ≤ H − d, so d < l + w < H. Let l_1 < … < l_k be all attachments strictly between 0 and d and choose a jump from each. These jumps belong to different components for different l_i, and to components different from that of J, so their interiors are disjoint. The jump from l_i crosses J, and the four arcs give the four cycles of (1). The jumps from l_i and l_{i+1} together with the arc from l_i to l_{i+1} and the arc between r_i and r_{i+1} that avoids 0 form a cycle of length y (if r_i = r_{i+1} this arc is a point); if r_i < r_{i+1} the two jumps cross, and the other two arcs give the second cycle. All these cycles are different from 𝒵.
𝒵 is the sum modulo 2 of the fundamental cycles of its chords. So every edge of 𝒵 lies in a fundamental cycle 𝒟 of a chord on 𝒵. For an edge between l_i and l_{i+1}, 𝒟 contains the whole arc from l_i to l_{i+1}, because it can leave 𝒵 only at attachments, and at least two jumps. So l_{i+1} − l_i + 2 ≤ a_0. ∎

**Circumference test.** Let m ≥ a_0 and let P_1 be the set of all c ≤ m that are in P or undecided (after the removals described in Section 2). So A ⊆ P_1. Suppose that no H > m which is in P or undecided satisfies the conclusion of Lemma 7 with P_1 in place of A and, if H > m + a_0 − 2, also the conclusion of Lemma 8 with P_1 in place of A. Then K has no cycle longer than m, so all cycle lengths of K belong to P_1. By Lemma 7, H ≤ max(m + a_0 − 2, 2m − g), so this is a finite test. The programs start with m = a_0 and pass to the smallest H that is not excluded, until the test succeeds or P_1 becomes too large. For Lemma 8 the programs list all pairs (w, t) with w + t ∈ P_1 and H − w + t ∈ P_1, take (d, s) and the (w_i, t_i) from this list, keep the triples (l, w, t) that satisfy also the other two conditions of (1), and decide by going through these triples in the order of l whether there is a sequence with l_{i+1} − l_i ≤ a_0 − 2 that satisfies condition (2) for each two consecutive triples. Condition (2) is needed: without it the test does not always end with a finite set P_1 of reasonable size (in the check made by the reviewer, 1,834 queries did not).

### 5.2 Density

Let P_1 be a finite set of integers ≥ 3 and b a positive integer. We want to prove: *every connected graph K whose cycle lengths all belong to P_1 has at most (b/1000)(v(K) − 1) edges outside a spanning tree.* This number does not depend on the tree. Take a depth-first search tree with root ϱ. Every other edge (now called a *back edge*) joins a vertex x to a proper ancestor x′; its length is ℓ = dep(x) − dep(x′) + 1 ∈ P_1. For a vertex v let K_v be the set of the back edges that start (with their lower end) in the subtree of v and end strictly above v. Such an edge is described at v by its *mark* (ℓ, h), h = dep(x) − dep(v); its upper end is ℓ − 1 − h ≥ 1 steps above v. The *surplus* of v is 1000·(number of back edges with lower end in the subtree of v) − b·(number of vertices of this subtree).

Conditions between back edges in K. Let v be a vertex; let e_1, e_2 ∈ K_v with marks (ℓ_i, h_i) and upper ends u_i steps above v (u_i = ℓ_i − 1 − h_i).
(C2) If the lower ends of e_1 and e_2 are in different branches at v (different children of v, or one or both are v itself, e_1 ≠ e_2), then 2 + h_1 + h_2 + |u_1 − u_2| ∈ P_1. (The two edges, the tree path between the lower ends through v and the tree path between the upper ends form a cycle.)
(C3) Let e_1, e_2 have lower ends in the subtree of one child of v, at distance δ, and u_1 < u_2, and let e_3 have its lower end outside this subtree, u_3 > u_1. Then 3 + h_3 + u_1 + δ + |u_2 − u_3| ∈ P_1. (From v down to the lower end of e_3, along e_3, along the tree to the upper end of e_2, along e_2, to the lower end of e_1, along e_1, down to v.)
(C4) Let e_1, e_2 have lower ends at distance δ and e_3, e_4 lower ends at distance δ′, such that the two tree paths between these lower ends are disjoint: e_3, e_4 start in the subtree of one child of v and e_1, e_2 outside it. If the tree path between the upper ends of e_1 and e_3 is disjoint from the one between the upper ends of e_2 and e_4, then 4 + δ + δ′ + |u_1 − u_3| + |u_2 − u_4| ∈ P_1. The same with e_3 and e_4 exchanged.

A *representative* is a triple (S, S_2, q): a set S of marks, a set S_2 of pairs of marks with a distance, and an integer q > 0. It *covers* the vertex v if every mark of S and every pair of S_2 occurs at v among the back edges which start in the subtree of v and end at least 2 steps above v (for a pair: two back edges with these marks whose lower ends have this distance), and the surplus of v is at most q.

Suppose a finite set 𝓡 of representatives, none of them with S = ∅, has the following property. Take any set of back edges starting at a vertex v with different lengths, and any finite sequence of members of 𝓡 (repetitions allowed), one for each of some children of v; add 1 to the heights of their marks; suppose that the conditions (C2), (C3), (C4) are satisfied for the marks and pairs in different branches. Form the set of all marks, of all pairs (the pairs of the children, and the pairs of marks from different branches with distance h_1 + h_2), and q = 1000·(number of new back edges) + Σ q_i − b; remove the marks and pairs that end only 1 step above v. If q > 0, then there is a member (S, S_2, q′) of 𝓡 with S and S_2 contained in the sets so obtained and q′ ≥ q.

Then every vertex v ≠ ϱ of positive surplus is covered by a member of 𝓡, by induction from the leaves: the children of nonpositive surplus can be omitted, the others are covered; the conditions hold for the marks and pairs that really occur, hence for the smaller sets of the representatives; back edges that start at v have different lengths, and their lengths and marks are all taken. A child of the root has no back edge that ends 2 steps above it, so it would be covered only by a representative with S = ∅. Hence all children of the root have surplus ≤ 0, and no back edge starts at the root. Adding up gives 1000·(number of back edges) ≤ b(v(K) − 1).

The programs compute 𝓡 by iteration, starting with 𝓡 = ∅ and adding what is missing, removing members that are implied by others. At the end all combinations of members of the final 𝓡 are formed once more; this last round is the verification of the property. If the same representative can be used too often (more than 6, or in the second program 8, children), if a representative with S = ∅ appears, or if a size limit is reached, the attempt is given up. Everything here is integer arithmetic.

## 6. The certificates and the programs

A certificate is a text file. The first line is `G γ` (root P = {γ}) or `A g` (root P = Q = ∅, no cycle shorter than g). Then the tree follows in preorder: `B c` is an inner node with the undecided length c, first the subtree for c ∈ P, then the one for c ∈ Q; `R u v` is an inner node with the interval [u, v], first the subtree with the block; `S m` splits a block, first the subtree for [u, m]. `W …` is a leaf refuted by the walk test with the parameters h_0, 4T, 2a_1, 2a_2, 4B/T, E_1, m_1, E_2, E_3 (the sets as binary numbers); `T 100z j 1000β` is a leaf refuted by the tag test; `X` is a leaf that is impossible because of the budget; `E` is the end.

Both programs accept all certificates (`logs/`):

| girth | tag leaves | walk leaves | first program (s) |
|---|---|---|---|
| 5 | 550 | 0 | 0.0 |
| 7 | 15 989 | 1 596 | 14.3 |
| 9 | 18 721 | 4 533 | 32.3 |
| 11 | 8 025 | 5 656 | 61.6 |
| 13 | 1 527 | 2 030 | 11.6 |
| 14 | 21 946 | 41 293 | 422.2 |
| 15 | 406 | 786 | 2.4 |
| 16 | 1 634 | 3 738 | 21.1 |
| 17 | 32 | 178 | 0.5 |
| 18 | 176 | 668 | 1.9 |
| 19 | 0 | 23 | 0.1 |
| 20 | 0 | 92 | 0.3 |
| ≥ 21 | 0 | 1 | 0.0 |
| total | 69 006 | 60 594 | |

The certificates were found by `code/search.cpp`. This program is not part of the proof. Two programs verify them; for every leaf they compute the state from the path in the tree and check all inequalities of the test.

 * `code/check_a.cpp` with `code/leafa.h` (C++). Real numbers are replaced by upper or lower bounds in double precision; after each operation the result is multiplied by 1 ± 2^{−49}.
 * `code/checkb/main.rs` (Rust), written separately, with other data structures; it rounds each operation to the next larger or smaller double, chooses other subdivisions for θ, ε and z, and has its own version of the density computation.

Both follow the formulas of Sections 2 to 5, so a mistake in these formulas would not be found by them. For this reason the inequalities were also tested on graphs (`tests/`): `test_pairs` lists all pairs of paths in small graphs and compares the probability of each class of Lemma 3 with its bound, and Lemma 2 with random tables; `test_large` tests Sections 3.3 and 3.4: for random finite sets C compatible with walk leaves it evaluates (3.6) and (3.7) directly for every h ≤ 260, without ranges, truncation or weights, and checks that the numbers obtained are at most F_h and that the sum in 3.4 is small enough; `test_two` compares Lemmas 4 and 5, `test_tag` Lemma 4, the circumference test and the density test with the true values in random graphs; `test_tree` follows random sets C through the trees and checks that the leaf reached is compatible with C and that the left side of (4.3) is at least the sum of the true payments for C. `controls.sh` checks that damaged certificates are rejected.

## 7. Limits

 * The girths 8, 10 and 12 (and 3, 4, 6, for which we refer to [P]) are not treated. For 8, 10 and 12 we do not know whether the method is sufficient (an earlier search for girth 8 left 1 125 leaves that neither test refuted), and the trees are too large: random sampling of the trees suggests about 10^7 leaves for girth 12 and more than 10^8 for girths 8 and 10 (numerical evidence only, with relative errors near 100 %). In the difficult states C contains long pieces of an arithmetic progression, such as 10, 12, 14, 24, 34, 44, 54, …
 * The verification uses floating-point numbers with outward rounding (IEEE 754 double precision, correctly rounded +, −, ×, /, √), and in `leafa.h` in one place the logarithm and the exponential function of the C library with a margin of 10^{−9}; the second program does not use library functions in the tests.
 * The proof was written by a program (Claude Opus 5.6) and has not been checked by a human mathematician.
 * Nothing is claimed for k ≥ 4, and nothing about uniqueness.

## References

[P] V. Psykovsky, version 1.0, 14 December 2026, doi:10.5281/zenodo.25189121 (paper and supplement).
