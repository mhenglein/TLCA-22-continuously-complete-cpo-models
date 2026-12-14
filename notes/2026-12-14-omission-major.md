# How concentrated can the output law be?

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proof

## Ordered deletion at loss one

Let H be an increasing contraction on subsets of m≥1 labels with |X ∖ H(X)| ≤ 1. Let n(Y) count preimages of Y, including zeros for unused outputs. For any fixed order let O remove the first selected label, sending ∅ to ∅.

**For each t from 1 to 2^m, the t largest fibre sizes of H have sum at most the corresponding sum for O.** Equivalently, the ordered fibre vector majorizes the one for H. The exact tail bound, writing x₊=max(0,x), is

    ∑_Y (n(Y)−s)₊ ≤ ⌊2^(m−s)⌋                      (integer s≥1),

with equality for O. Thus O minimizes Shannon entropy and every positive-order Rényi entropy under fair input. At s=1 this recovers the image bound at loss one.

There is a weighted form. Take independent bits at a common probability 1/2≤p<1. Denote this law by μ, put r=p/(1−p), and let

    n_p(Y)=Pr(H(X)=Y)/μ(Y),     X∼μ.

For every z≥0 the expectation of (n_p(Y)−z)₊ with Y∼μ is largest for O. In particular the mass of the image under μ is at least 1−p, a form of the [weighted estimate](../research/approaches/A019.md#a-weighted-question-at-all-ranks). At p=1/2 these ratios are the fibre sizes. At other biases the comparison concerns likelihood ratios. We draw the Shannon conclusion above only for fair bits.

## Proof by disjoint cubes

For a set Y write

    C(Y)={i outside Y | i ∉ H(Y+i)},     c(Y)=|C(Y)|.

Then C decreases with Y. The only possible preimages are Y and Y+i with i∈C(Y). Conversely every such Y+i gives Y since it cannot lose a second label. Hence

    n_p(Y) = 1_{H(Y)=Y} + r c(Y).

Fix an integer 1≤s≤m and let A={Y | c(Y)≥s}. This is a downset. On A the ratio is at least rs. Outside A it is at most 1+r(s−1)≤rs. For Y∈A put

    B(Y)={i∈C(Y) | Y+i∉A},         b(Y)=|B(Y)|.

The cubes [Y,Y∪B(Y)] for Y∈A are disjoint. Indeed if Y⊊Z are both in A, any i∈Z∖Y satisfies Y+i∈A, so the first cube cannot contain a superset of Z. If incomparable Y,Z have intersecting cubes, take i∈Y∖Z and j∈Z∖Y. Then i∈C(Z) and j∈C(Y). By monotonicity H({i,j}) would miss both labels, impossible.

All of A maps into A. The inputs outside A mapping into A are precisely the sets Y+i just used in B(Y). They are counted once each. Consequently

    E_μ (n_p−rs)₊ = μ(H⁻¹(A)) − rs μ(A)
                  = ∑_{Y∈A} μ(Y)(1+r(b(Y)−s))
                  ≤ (1+r)^(−s) ∑_{Y∈A} μ(Y)(1+r)^b(Y)
                  ≤ (1−p)^s.

For the first inequality use (1+r)^a≥1+ra for integer a=b(Y)−s. For a<0 the right side is nonpositive since r≥1. For the last inequality the summands are exactly the disjoint cube masses.

For O the candidates in C(Y) are the labels preceding all members of Y. For ∅ these are all labels. The downset A consists of sets avoiding the first s labels. Each B(Y) is those first s labels and the cubes partition the Boolean lattice. This proves equality. At z=0 every expected excess is one. At z=1+rm it is zero. For O the possible ratios are 0,r,…,(m−1)r and 1+rm. Its expected excess is affine between consecutive breakpoints, and for any H the expected excess is convex in z. Interpolation proves the full comparison.

In particular μ(im H)≥μ(im O)=1−p by taking z positive and smaller than all positive ratios. For fair input the displayed integer bound follows by multiplying by 2^m, with all tails zero at s>m. The top-t sum is the minimum over integers s≥0 of

    ts + ∑_Y (n(Y)−s)₊,

attained at the t-th largest size. This proves majorization. On the integers 0 through m+1 every convex function is affine plus a nonnegative combination of (x−s)₊, by taking successive differences of slopes. Apply this to x log₂ x, valued zero at zero, and to x^α for α>1 or −x^α for 0<α<1. This gives the entropy assertions with their respective signs.

## Several losses under a size hypothesis

For 0≤d≤m suppose H has |H(X)|=max(0,|X|−d) **at every input**. The same comparison holds with O deleting the first d selected labels or the entire input if smaller. Under this stronger size assumption the likelihood-ratio comparison extends to the full range 0<p<1.

For each d-set T put M(T)={i outside T | H(T+i)={i}}. Then

    H(T∪Y)=Y   if and only if   Y⊆M(T)       (Y disjoint from T).

Indeed for i∈Y, H(T+i) is a singleton and is contained in Y in the forward direction. Conversely every i∈Y survives when Y⊆M(T) and the size law excludes any more. Hence the inputs of size at least d partition into the intervals [T,T∪M(T)]. To see uniqueness take T=X∖H(X). Consequently for 0≤j≤m−d

    ∑_T binom(|M(T)|,j)=binom(m,d+j).

These equations determine how often each size |M(T)| occurs by downward substitution. The histogram therefore agrees with ordered deletion. There the sets M(T) are nested suffixes of the order.

The contribution of T to n_p(Y) is r^d times the indicator of Y⊆M(T). The inputs of size below d contribute an additional fixed multiple of the indicator of Y=∅. For any event A of μ-mass a, the integral of each indicator on A is at most the lesser of a and the indicator's total mass. The bounds are simultaneously attained for the nested indicators of ordered deletion, allowing a fractional last atom to give exactly mass a. Indeed sort the points by how many nested indicators they belong to, largest first. This proves the weighted comparison by taking A={Y | n_p(Y)>z}, adding the bounds and subtracting za. A fractional selection with values in [0,1] cannot beat the sum of positive parts. At p=1/2, taking a=t/2^m gives the partial sums directly. The cases d=0 and d=m give the identity and constant maps respectively.

### A restriction in a smallest failure of the unweighted comparison

Write F(m,d,t) for the top-t sum for ordered deletion, padding by zeros and allowing d≥m. For m,d≥1 one has

    F(m,d,t)=F(m−1,d,t)+F(m−1,d−1,t).

The first label never survives. Its two input slices use the ordered rules at d and d−1. The two fibre vectors on the remaining ground set have a common decreasing order. Put ∅ first, then sort nonempty Y by decreasing number a of labels preceding the first member of Y. The fibre size on Y is binom(a,d) at loss d, and the empty fibre has size ∑_{j≤d} binom(m−1,j).

Suppose there were a failure of the top-t comparison with m minimal over all d, at some 1≤d<m. Let T be any family of t outputs violating it. **Every label occurs in T.** Otherwise take i absent throughout T. Restricting to inputs without i gives at most F(m−1,d,t) hits. In the other slice keep only those inputs on which i is lost. They form a downset after removing i. The projected map there loses at most d−1 labels, and extending it by the identity elsewhere gives an increasing contraction with the same bound. Hence this slice gives at most F(m−1,d−1,t) hits, impossible.

Also each i must occur on some input of size d+1. Otherwise on the slice containing i the map after projection has a survivor on every d-set, giving loss at most d−1. The t target rows may project to fewer than t values. The recurrence still contradicts failure. This restriction is on the stronger majorization question and does not assume a first failure of the image count.

## Limits and checks

Without the size assumption the lower bound p≥1/2 matters. On two labels let H return the pair when both are present and ∅ otherwise. The image has μ-mass (1−p)²+p²<1−p for 0<p<1/2. Thus the full weighted comparison fails there.

For d≥2 the disjointness step fails even for unions of single winners. At loss two on three labels take H empty on all proper subsets and choose any singleton on the full input. Taking A to be all inputs of size at most one, the cubes of two singleton inputs both contain their pair. Here this A also equals {Y | c(Y)≥2}. Moreover Y+i losing i need not give Y. This obstruction to the proof leaves open the analogous majorization by deleting the first d selected labels.

That general majorization would imply the all-rank bound by taking s=1, since ordered deletion has exactly 2^(m−d) values. It would also bound the fair-input Shannon loss by 2d. In fact for ordered deletion one can reveal input bits until d selected labels have been seen or the input ends. The output supplies the remaining bits. The expected number revealed is at most 2d, since each revealed bit is still fair before revealing it. The chain rule bounds the conditional entropy by this expected cost. The [ordered examples in C031](../research/claims/C031.md) approach this constant. A failure of majorization alone would give neither a smaller image nor a model counterexample.

Run `python3 results/omission_rank_major.py` with Python 3.11 or later and assertions enabled. [Code](../results/omission_rank_major.py) · [Output](../results/omission_rank_major.txt). No solver, seed or timeout is used for these controls.

The controls sort the actual fibre sizes directly for all 2, 9, 216 and 160,000 increasing contractions through four labels, and for all 61,102 tables on five labels obtained as unions of one winner on sets of size two through five. All partial sums pass, including at losses greater than one. For loss at most one they also sum actual masses at every breakpoint for p=1/2, 3/5, 2/3 and 3/4. The [small controls](../results/chain_control.py) supply the generator of all maps. Separate heuristic searches on five to nine labels by local changes to winners and occasional additional survivors gave no counterexample. They were incomplete and play no role in the proof.
