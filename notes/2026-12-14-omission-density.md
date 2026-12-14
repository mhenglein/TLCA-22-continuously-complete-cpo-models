# How rarely can a selected label be lost?

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs

## Results

Let H preserve inclusion on all subsets of m labels and satisfy H(X) ⊆ X, |X ∖ H(X)| ≤ d. We allow d to be an upper bound. Write k=m−d. On a fair random input, force i present and let u_i be its probability of being discarded. For fixed d≥1 put

    b_d(m) = max_H min_i u_i,       a_d(m) = min_H |im H| / 2^(m−d).

These extrema are over all such maps. The worst possible best-label probability has the following exact exponential rate.

    b_d(m) = 2^(−m/(2d) + o(m))      as m tends to infinity with d fixed.

The normalized minimum a_d is nonincreasing for m≥d and its limit a_d(∞) is effectively approximable from a finite number of labels. In particular

    0 ≤ a_d(n) − a_d(∞) ≤ 2^(d−1) ∑_{m>n} b_d(m)
                         ≤ 2^(−n/(2d) + o(n)).

The second inequality here specifies an asymptotic upper rate only. The proof includes an explicit finite bound. There is no matching lower rate claimed for the difference. The full counting question is whether a_d(∞)=1 for every d. An arbitrarily small error at one fixed d would still allow the limit to be strictly below one.

The equivalence uses [complementation](../research/approaches/A040.md#target-and-route). The discarded labels have empty output by monotonicity and contraction. Conversely we may reset a contraction to empty on inputs of size at most d before complementing, which can only decrease its image size. At d=0 only the identity is possible.

## From one coordinate to the count

Project away label i in the two maps obtained by fixing it absent or present. Both still lose at most d labels on the other m−1 coordinates. Each has at least 2^(k−1) a_d(m−1) outputs. All the first outputs lack i. Of the second outputs, at most 2^(m−1) u_i fail to have a witness retaining i, since distinct missing projected values need distinct bad inputs. Hence at least

    2^(k−1) [a_d(m−1) − 2^d u_i]

distinct original outputs contain i. This counts omissions on the extensive side. Adding the first outputs and choosing i minimizing u_i proves a_d(m) ≥ a_d(m−1) − 2^(d−1) b_d(m). Adding an independent identity label proves the opposite monotonicity bound a_d(m) ≤ a_d(m−1). Also a_d(d)=1. Summing gives the first estimate for the difference from the limit.

For any s>d, fewer than s labels can have u_i > b_d(s). Otherwise restrict the inputs to s such labels. The probabilities of losing them can only rise when other labels are absent. This contradicts the definition of b_d(s). In particular the one-label argument controls all but a bounded number of labels for a fixed tolerance and d.

## An explicit finite estimate

For m>d and β=(d/(d+1))^(1/d),

    b_d(m) ≤ 2^(-(1−β)(m−d)) + 2^(1−m) ∑_{j=0}^{d−1} binom(m−1,j).       (1)

We include the elementary shadow argument. It is a form of the [Lovász version of the Kruskal–Katona theorem](https://page.math.tu-berlin.de/~felsner/Lehre/DSI23/Skript-DSI_2021.pdf#page=92). For a family of E d-sets, a clique of size t≥d is a t-set all of whose d-sets belong to the family. If E ≤ binom(q,d), with q real and q≥d, the number of t-cliques is zero when t>q, and for t≤q is at most

    E binom(q,t) / binom(q,d).

Use falling products for real upper arguments. A single t-clique already needs binom(t,d) edges, proving the vanishing claim. The estimate is immediate at t=d. For d=1 use binom(E,t)/E ≤ binom(q,t)/q when E≥t. Otherwise, for t>d≥2, let E_v count the edges through v. If E_v ≤ binom(q−1,d−1), apply induction to the (d−1)-sets obtained by deleting v from these edges. There are at most E_v binom(q−1,t−1)/binom(q−1,d−1) cliques through v. If E_v is larger, the remaining edges away from v number at most binom(q−1,d). Every t-clique containing v gives a (t−1)-clique there, so induction gives at most binom(q−1,t−1), also within the preceding bound. Sum over v and divide by t, using ∑ E_v=dE.

Choose a winning label in H(W) for every (d+1)-set W. Such a label exists by the loss bound. Some i wins at least binom(m−1,d)/(d+1) times by averaging. The d-sets of other labels on which i fails to win upon addition therefore number at most β^d binom(m−1,d). Take q=d−1+β(m−d). Each factor q−j is at least β(m−1−j) for 0≤j<d. When q≥d the shadow estimate applies. When q<d there are no edges, by the same product comparison.

If i is lost, all d-sets of the other selected labels must be among these failures, by monotonicity. The number of possibilities of size at least d is at most 2^q. Indeed the binomial sum through floor(q) is at most 2^q, by Taylor's formula for (1+x)^q at x=1 about zero with nonnegative remainder. Add the smaller sizes and divide by 2^(m−1) to get (1).

For example at d=2, n≥2, putting a=1−√(2/3) gives the finite bound

    a₂(n) − a₂(∞) ≤ 2 [ 2^(−a(n−1))/(1−2^(−a)) + (n+2)2^(1−n) ].

For any fixed d the first term of (1) sums geometrically. For m≥4d the ratio of successive second terms is at most 2/3, by binom(m,j)/binom(m−1,j)=m/(m−j). This gives an explicit tail at every n by summing finitely many initial terms if necessary. No enumeration of the minimizing maps at large n is claimed. [Integer controls](../results/omission_rank_density.txt) give an upper bound of 18/10^7 for this error at n=128, using 2^(−a)<881/1000. This does not bound 1−a₂(128).

## The sharp rate

### A covering observation

A hypergraph on at most m vertices consists here of sets of a fixed size j≥1. An independent set contains no edge. Fix 0<δ<1. Every independent set is contained in F ∪ W with |F|≤B, where W spans at most δ m^j edges. For one hypergraph a list of at most (m+1)^B such pairs suffices. We may take

    B(1,δ)=0,   B(j,δ)=⌈2/δ⌉ (1+B(j−1,δ/2))    for j≥2.

We give the proof to specify exactly what is needed from the [hypergraph container method](https://arxiv.org/abs/1204.6595). For comparison see also the [short proof by Nenadov and Pham](https://arxiv.org/abs/2408.08514). No quantitative result from these papers is assumed.

At j=1 use the vertices outside the singleton edges. Otherwise start with all vertices available and F empty. For an independent set S, while more than δ m^j edges remain on the available vertices, choose a vertex of maximum degree, breaking ties in a fixed order. Discard it if outside S. If it belongs to S, record it in F and remove it. Its link, the (j−1)-sets left by the incident edges, has more than δ m^(j−1) edges by averaging. The remaining part of S is independent in this link. Use the induction list at δ/2 with the same ambient bound m. Add the resulting exceptional set to F and restrict the available vertices to the resulting W for the link, removing the recorded vertices. Every still needed member of S is available.

Each recorded choice removes more than δ m/2 vertices from consideration. Indeed at least (δ/2)m^(j−1) link edges disappear and each removed vertex costs at most m^(j−2) such edges. Thus there are at most ⌈2/δ⌉ recorded choices. To reproduce the final pair use a list of these vertices in order, attaching the index of the link choice at each, with a null symbol for unused positions. All intervening maximum-degree deletions are determined by the list, including the final deletions until the density test succeeds. This gives the asserted count and size of F.

### Applying the observation to every label

Fix 0<ε<1/(2d). Put c=1/(2d)−ε, take an integer s≥1/ε and δ=ε/(4s^(d+1)). For each i let E_i be the family of d-sets winning for i on addition, using the fixed choices above. For m≥s some i has the following property.

> Every set W of other labels spanning at most δ m^d edges of E_i omits at least cm of the other labels.

Suppose otherwise. For each i choose such a W_i omitting fewer than cm others. On the m labels join i to all labels different from i outside W_i, treating the edges as undirected. This gives fewer than cm² edges. A uniformly sampled s-set has expected edge count below cs², since each edge survives with probability s(s−1)/(m(m−1)).

A graph on s vertices with no independent (d+1)-set needs at least s²/(2d)−s/2 edges. Indeed the vertices preceding all their neighbors in a random order form an independent set of mean size ∑_v 1/(1+deg v) ≥ s²/(s+2|E|), by Cauchy–Schwarz. Thus the sample contains an independent (d+1)-set with probability at least dε. To see the constants, the required edge count without one exceeds the expectation by at least εs²−s/2 ≥ εs²/2, and the requirement is at most s²/(2d).

But each independent (d+1)-set has a winner i, and its remaining labels form an edge entirely in W_i. There are at most δ m^(d+1) such sets. Each lies in the sample with probability at most (s/m)^(d+1), so the chance of even one is at most ε/4. This contradiction proves the property.

Whenever that i is lost, the other selected labels form an independent set of E_i. Apply the covering observation with j=d. Each W has at most m−1−cm vertices. Consequently

    b_d(m) ≤ (m+1)^B 2^B 2^(−cm),     B=B(d,δ).

Since ε can be arbitrarily small, this proves the upper rate, also for the sum of the bounds over m>n by geometric decay for fixed d and ε.

### Examples attaining the rate

Split the m labels as equally as possible into d nonempty groups. Within each group orient all pairs so each vertex beats at most half the group size. For odd sizes use cyclic order and beat the next (size−1)/2 vertices. For even sizes do this on one more vertex and delete it. Return every selected vertex beating at least one other selected vertex in its group. At most one label per group is lost. The loss d is attained by taking one in each group. A forced i is lost exactly if all the vertices it beats are absent. Thus every u_i is at least 2^(−⌈m/d⌉/2). Resetting outputs to empty through size d only increases these probabilities and keeps the loss bound. This gives the matching lower rate.

These examples satisfy the graph theorem in the [activation note](2026-12-14-omission-activation.md), with arcs pointing toward winners. They give a limitation of the rate of this coordinate estimate. They do not show that the minimum output count falls below the target. The constants in the sharp rate depend on fixed d. This proof does not give the o(d) exponent loss for arbitrary slowly growing d needed by [C030](../research/claims/C030.md).


## Finite checks and next step

Run `python3 results/omission_rank_density.py` with Python 3.11 or later. The [direct test](../results/omission_rank_density.py) computes b_d(m) for 1≤d<m≤5. A union of arbitrary chosen winners inside the input lies in every map respecting those choices. Conversely that union has loss at most d, since any d+1 lost labels include a winner. Thus these tables suffice to maximize the minimum loss probability. The controls also check every input of the tournament examples through m=12, including m=d. All arithmetic is exact, with no solver, random seed or timeout.

Can one prove that an image just above the target either has a structure giving the target at subsequent steps, or has surplus greater than the remaining tail? The estimate alone does not prevent a small loss at an arbitrarily late stage.
