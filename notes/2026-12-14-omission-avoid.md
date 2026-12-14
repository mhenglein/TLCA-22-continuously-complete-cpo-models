# Two winners need never form an edge of a prescribed sparse graph

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary probabilistic proof

## Result

For each s-set T from m labels choose a winner w(T)∈T. The [co-winner graph](2026-12-14-omission-paired.md) G joins different labels winning on inputs differing by one swap. Write d=s−1 and k=m−d.

**There are selectors for which every label has Ω(s ln s) other labels it never wins alongside.** In particular the proposed lower bounds k−1 on maximum degree and binom(k,2) on edge count both fail, even with d=o(k). Indeed binom(m,2)−binom(k,2)≤md, while binom(m,2)−|E(G)|=Ω(ms ln s).

More precisely, let b be any sufficiently large multiple of a fixed integer specified below. Put a=10b, s=a+b, N=b^50 and m=2N. For an absolute ε>0 put D=ε b ln b. We construct a bipartite graph A on two parts of size N with degrees between D and 2D. Then we choose w so that no edge of A is an edge of G. The proof works for **every** such A with the two additional sparsity properties in the next section. The union of winners can still give almost the whole cube as its image. The missing pairs [defeat linear tests](2026-12-14-omission-exterior.md) while leaving both the actual count and the model conjecture open.

The idea is to switch the winning side at a fixed number of selected labels. At a boundary input on one side we will protect several possible winners against every choice already in the common part of the neighboring inputs. The remaining threats come from labels inserted in one swap. We thin the choices so the probability that a protected candidate escapes all these threats is large enough to apply the local lemma.

Throughout, fix linear orders on both parts, called plus and minus. For
u plus and C a set of minuses, write d_C(u) for its number of neighbors in C.
Use of the standard symmetric local lemma below only needs the elementary
fact that events with probabilities exp(−Ω(√b)) and a dependency graph of
degree polynomial in b can all be avoided. Indeed, for maximum dependency degree Δ≥1
and x=1/(Δ+1), if each probability is at most x(1−x)^Δ, then conditional on
avoiding any collection of other events the probability remains at most x.
Induct on the size of the conditioning collection, first conditioning on
non-neighbors, then losing a factor at most (1−x)^(-1) for each neighbor
by the induction hypothesis. This yields the positive avoidance probability.
All dependency graphs below join events sharing a variable.

## The graph and the switch

Take A with no four-cycle and at most 1.2t edges induced by any t≤4b
vertices. Such a graph with the required degrees exists. With N=b^50,
take possible bipartite edges independently at probability 1.5D/N.
By elementary binomial tails all degrees are between 1.2D and 1.8D with
probability tending to one. For each t≤4b, the chance some t vertices span
more than 1.2t edges is bounded by

    (2N)^t (O(tD/N))^(1.2t)

by choosing vertices and edges, using binom(n,j)≤(en/j)^j. This sums to
o(1), since even at t=4b the base 2N·O(tD/N)^1.2 tends to zero. Two different four-cycles sharing a vertex have a connected union
with e≤8 edges and at most e−1 vertices. The expected number of such pairs
is O(D^8/N). Delete one edge from each of the disjoint four-cycles. Each vertex loses at most one neighbor.

For a set C of at most b+1 minuses define

    Q_C={u: d_C(u)≥2},  D_C={u: d_C(u)=2},  E_C={u: d_C(u)=3},
    ρ_C(v)=|N(v)∩Q_C|   for v∈C.

Then |Q_C|<2b, since 2b such vertices with C would span at least 4b edges,
and ∑ρ_C(v)≤4b. For B=C−x the value ρ_B(v) at each remaining v either
stays fixed or decreases by one, by absence of four-cycles. At most ρ_C(x)
values change, from common neighbors with x of degree two in C.

Choose plus whenever the input contains at least a pluses, and minus
otherwise. Only the two sides of this switch need care. Write

    X=(P,B),   |P|=a,   |B|=b,     choose plus,
    Y=(R,C),   |R|=a−1, |C|=b+1,   choose minus.

They are adjacent exactly for P=R+u, B=C−x with u outside R and x in C.
For Y call the winner on X old if in R, fresh if u. We will give each X
a pool of possible winners. For every Y a positive fraction of v in C
will be safe from all old winners. At those v the total sum of probabilities of hits by fresh
winners will be bounded by a constant plus a small multiple of ln b.

## Pools where many pluses have two neighbors

Set η=1/100, σ=η/100, h=ησ/1000. All rounding can be avoided in the fixed
fractions by taking b divisible as necessary. For B of size b, let S_B
be the first σb vertices in B with ρ_B(v)≤20. There are enough since
∑ρ_B≤4b. Use the same rule on sets C of size b+1.

Call X dense if |P∩D_B|≥ηb. Make a sorted list

    A_X={p in P∩D_B : p has no neighbor in S_B}.

It has at least ηb−20σb entries. For each B independently mark each of
positions 1,...,ηb/2 independently with probability b^(-1/2). On dense X
the pool consists of entries at those marked positions, using the same
marks for all P. Write H₀=√b. We claim marks can be fixed with the following
three properties.

1. For each B there are between ηH₀/4 and ηH₀ marks.
2. For every Y, at most σb/20 vertices of C are adjacent to an old p in
   a neighboring dense pool that had degree three in C.
3. For every Y and plus u outside R, at most K H₀ deletions x in C give
   a dense X with u in the pool, for K=8192.

For property 2 fix C and R∩Q_C. For each x delete x and use just R for the
plus list before insertion of u. An old p of degree three in C can enter
the pool only when x is a neighbor of p. Its position is either its old
position or one more, since insertion can only add one entry. The old list
is determined by R∩Q_C, because D_(C−x)⊆Q_C. Across all x there are at most
6|E_C|≤12b possibly relevant mark variables. For each marked position at
most two old entries are possible, touching at most six vertices in C.
For at least σb/120 of the relevant variables to be marked has probability
exp(−Ω(b log b)) by the binomial bound. Union over at most 2^(2b) choices
of R∩Q_C is harmless. This gives the required property as one good event
per C.

For property 3 compare the list on R+u using C to that using C−x.
The change of D involves at most ρ_C(x) labels. The first σb low-ρ vertices
change by symmetric difference at most 2(1+ρ_C(x)), by the deletion rule
for ρ. Each vertex in either selected set has ρ_C at most 21. Thus the two
plus lists have symmetric difference at most 50(1+ρ_C(x)). Taking j to
be one plus the number of entries strictly before u in the C list, even
if u is absent there, the rank of u when present on C−x is within
50(1+ρ_C(x)) of j. For each integer j from 1 to 2b+1 this gives at most 602b
possible mark variables over all x, by ∑ρ_C≤4b. With probability
1−exp(−Ω(H₀)) at most K H₀ are marked by a binomial tail bound,
simultaneously for all these j. This controls every R,u without any union
over them.

The elementary estimates here follow for example from
Pr(Z≥t)≤(e·EZ/t)^t for a sum Z of independent Bernoulli variables and
the exponential tail at any fixed relative deviation. The first property
also fails with probability exp(−Ω(H₀)) per B. Use one event per B and
one combined event per C for the last two properties. Each B belongs to
N−b choices of C, each C uses only b+1 sets B, so maximum dependency
degree is at most (b+1)(1+N−b). The local lemma therefore fixes the marks.

## The other pools

Choose an integer t=2^256 and a fixed integer W=10^13 t>1000t/h. Require b a
multiple of W and the earlier constant denominators. Fix a function f
on W-bit words with at least hW/2 ones. It selects one of the first t
ones. For each W-bit word z, at most W/20 zero positions can, upon changing
that one position to one, give a word where f is defined and selects the
changed position. Such f exists by taking independent uniform choices among
the first t ones. For each fixed z, its single-bit changes use distinct
independent choices, each with probability ≤1/t of the stated outcome.
The union bound for failure on some z is at most 4^W t^(−W/20)<1.

In a non-dense X, a bin v in B consists of the pluses p in P with v their
only neighbor in B. A bin is occupied if nonempty. Call a plus with no
neighbor in B neutral. Use one of the following pools, in this order.

* If at least hb bins are occupied, partition the ordered B into consecutive
  blocks of length W. Apply f to the occupancy word of every block with at
  least hW/2 occupied bins. Use the first plus of each selected bin.
* Otherwise if bins of size at least two have total size at least hb,
  use the first hb pluses in their union.
* Otherwise use the first hb neutral pluses.

There are at least hb/(2W) selected bins in the first case by counting
occupied bins. In the last case fewer than 2hb pluses are in bins and
fewer than 2b in Q_B, leaving plenty of neutrals. All these pools thus
have size at least c b for c=h/(2W).

For a fixed R,B, over every insertion of u, the union of old entries that
can occur in these three kinds of pools has size at most 4hb. In the first
case at most t original occupied bins per block can contribute old entries,
each at most its first old plus. In the second, an original bin of size
one may become eligible. There are fewer than hb of these if the second
case can occur, and otherwise at most the original first hb entries from
bins of size at least two can occur. In the last case use the original
first hb neutrals. This proves the bound since t/W<h.

## Protecting vertices in each Y

Fix Y=(R,C), q=|R∩D_C|. We give at least σb/4 vertices v of C with

* ρ_C(v)≤20 and no possible old winner adjacent to v,
* at most a constant number of deletions x for which a neighboring
  non-dense X can have a fresh winner adjacent to v, allowing u to vary.

For dense X the corresponding fresh bound in the second item is unnecessary.
Any fresh adjacent u must be among the ≤20 neighbors in Q_C of v, and
property 3 limits each u to K H₀ exposures. Throughout discard the ≤σb/20
vertices of property 2, so old dense winners of degree three in C do not
matter.

**Case q≥2ηb.** Start with the first σb/2 vertices in C of ρ_C≤20.
For x≠v with ρ_C(x)≤σb/8, such v remains in S_(C−x). Hence an old dense
winner of degree two in C cannot threaten it. For x=v such a winner has
only one neighbor left and is ineligible. There are at most 32/σ other
deletions. For each of them, each marked rank admits at most two possible
old entries, so discard at most (32/σ)·6ηH₀=o(b) vertices in total.

To permit a non-dense neighboring X we must lose at least ηb original
degree-two entries by deleting x, so at most 4/η choices of x are possible.
The union bound of 4hb old entries per such deletion costs at most
(4/η)·8hb vertices, since each has degree at most two in C. This is less
than σb/20. The two required properties follow.

**Case q<2ηb.** Discard all vertices touched by a member of R∩D_C, at
most 4ηb vertices. This removes the remaining possible old dense threats
and also all old degree-two threats in the other pools. Discard vertices
with ρ_C>20, at most b/5. Form bins for R,C as before and let r be the
number occupied. If r≤2hb discard all occupied vertices. Otherwise every
non-dense neighbor uses the first, block-based pool, since deletion loses
at most one occupied bin and insertion cannot lose more.

Use the occupancy word for R,C. Take its two length-b views obtained by
dropping the first or the last position and cutting into W-blocks. For
each view discard the first t+1 occupied positions in every block and the
at most W/20 zero positions per block from the exceptional set for f.
The total discarded in these two views is at most 2(t+1)b/W+b/10.

These exclusions protect against every old non-dense winner. Indeed an old
winner of degree zero in C has no neighbor there. An old winner of degree
one in C can threaten only its own occupied bin v. When occupied vertices
were not discarded wholesale only the block pool is used. For x=v, the
winner has become neutral. For x≠v, deletion and insertion cannot remove
occupancy at any other surviving bin. The B-block containing v agrees in
positions with one of the two views except possibly at the deletion. More
precisely, when x follows v, the preceding positions in the block agree
with the view dropping the last position. When x precedes v, the preceding
positions include all those preceding it in its block of the view dropping
the first position except possibly x itself. Thus if v is among the first
t occupied bins on B it was among the first t+1 in one of the views.

For fresh threats at v from non-dense X, allow x=v and all deletions
within W positions of v. Also allow every x such that an original
p∈R∩D_C with neighbors x,z has z within W positions of v. Over all v
the number of these latter exceptions is at most 4b(2W+1) by ∑ρ_C≤4b.
Discard vertices with more than 100(2W+1) such exceptions, at most b/25.
For all other deletions x the block at v agrees with one of the two
views and its old occupancy word is unchanged. Indeed an original plus
can enter a new bin only by losing one of two neighbors. For an incoming
u to threaten v it must have v as its only neighbor in B. It therefore
affects occupancy only at v. If v was occupied it cannot be selected in
the block rule by the occupied-rank exclusion. If empty, the f exclusion
applies. In the latter case the bin cannot be used in the second pool
either, and a neutral cannot touch v. This proves the fresh property.
The discarded counts leave more than σb/4 vertices.

## Choosing winners

We can bound the exceptional non-dense deletions at each protected vertex by
J=max(4/η,101(2W+1)). Take ε=c/(24J), with c=h/(2W) as above.
These constants are independent of b. Require b divisible by W and by
the denominators of the fixed rational fractions used for list lengths.

Now independently choose a uniform winner from each X pool. At any protected
vertex v for Y there are at most 20K H₀ dense fresh threats of probability at
most 4/(ηH₀) each. In the other neighbors at most J deletions x each allow
at most 2D choices of u by the degree bound, each with probability at most
1/(cb). Thus the sum of the hit probabilities is at most

    80K/η + (2Jε/c) ln b.

Each probability p tends uniformly to zero. By independence over X and
ln(1−p)≥−2p for 0≤p≤1/2, the probability v is unhit is at least b^(−1/3)
for sufficiently large b.

Keep a constant fraction of the protected vertices so no two share a plus
neighbor of degree two or three in C. Greedy deletion works since each
vertex conflicts with at most 2·20 others. For a fixed Y each neighboring
X has just one possible fresh label u. Only choosing it can hit any
protected vertex. When eligible it has degree at most three in C by the
pool rules, so it can hit at most one of the retained vertices. Thus the
hit events for different retained vertices depend on **disjoint** sets of
independent X variables. The probability every retained vertex is hit is
at most (1−b^(−1/3))^Ω(b)=exp(−Ω(b^(2/3))).

Each event depends on at most (b+1)(N−a+1) adjacent X variables, each used
by a(N−b) adjacent Y, so the product bounds the dependency degree. A second
local lemma application fixes the winners so every Y has an unhit v. Choose
such a v there, for instance the first. The other inputs can take arbitrary winners on their
prescribed side since they have no opposite-side neighbors.

## Actual outputs

Complete the remaining choices so the contraction taking the union of
winners inside each input has almost the full image. Indeed choose uniformly
and independently on the prescribed side at all remaining inputs. For any
set Z containing at least N/3 of each side and each plus p in Z, use all
s-subsets containing p with a+1 pluses and b−1 minuses. There are at least
binom(floor(N/3),b−1) such choices and each selects p with probability
1/(a+1). Similarly for a minus in Z use a−2 pluses and b+2 minuses, with
at least binom(floor(N/3),a−2) choices. The chance of missing any specified
member is at most exp(−Ω(N²)), even using just binomial coefficients with
lower index three in these bounds. Union over at most 2N·2^(2N) pairs.
Hence we may ensure H(Z)=Z for every such Z. These Z alone give
(1−o(1))2^m outputs and (1−o(1))2^(m−1) at every label, by binomial tails.

This H is increasing and contractive. It loses at most s−1 since any s
lost labels would include their own winner, and it loses s−1 on that
size. On (s+1)-sets its co-occurrence edges are exactly the co-winner
edges under discussion. Thus this construction meets the actual image
and one-label targets by a wide margin while refuting the degree lemma.

Indeed on the middle layer |Z|=d+⌊k/2⌋ all but an o(1) fraction of inputs are balanced. For example the plus count is hypergeometric of mean |Z|/2 and variance at most N, by negative covariance of the inclusion indicators. Hence the image there also exceeds binom(k,⌊k/2⌋). For r=⌊k/2⌋ the ratio binom(m,d+r)/binom(k,r) is the product of (k+j)/(r+j) over 1≤j≤d, so tends to infinity.

This does not satisfy the full [C030](../research/claims/C030.md) side conditions on the union of the winners. For large d, the second one requires every pair as an actual output at size d+2, impossible here.

## Checks and limits

The [arithmetic checks](../results/omission_rank_avoid.py) verify the slack in the constant choices and the block-shift implications on short lists. Run `python3 -B results/omission_rank_avoid.py` with assertions enabled. [Transcript](../results/omission_rank_avoid.txt). Existence is proved asymptotically. No graph or table of the required size is enumerated. The [positive small-loss results](2026-12-14-omission-paired.md) still apply. The unresolved problem is to count distinct outputs, allowing a row of many winners even though numerous pairs are missing.
