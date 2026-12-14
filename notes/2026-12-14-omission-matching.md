# Counting recoverable traces from disjoint witnesses

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proof

## Main estimate

Let H be an increasing contraction of subsets of m labels with loss at most d. For every i suppose there are q pairwise disjoint d-sets W avoiding i with i ∈ H(W+i). The families for distinct i may overlap. Let k=m−d.

**If q ≥ 0.62·2^d and d is sufficiently large, H has at least 2^k outputs and each label occurs in at least 2^(k−1) outputs.** In fact there is exponential surplus in d. This improves the [fixed-input argument](2026-12-14-omission-winners.md#a-sufficient-number-of-disjoint-wins) for output counts. Some inputs can still be recovered when selected labels disappear. We do not get the same improvement for the number of inputs H fixes.

For d=o(k), removing the C030 boundary tails, of size 2^o(k), still leaves more than 2^(k−1) occurrences per label. The [reduction](2026-12-14-omission-winners.md) would require handling q=o(2^d), and then seeks a bound at just one label. The examples there rule out a general statement about each prescribed label at much smaller q.

## The core and outside activations

As in the fixed-input argument write u_i for the loss probability with i present and the other bits fair, and take S to consist of the s=⌈2^(3d/4)⌉ largest u_i. The hypotheses guarantee m>s for large d. For a fair input the probability that **any** selected label outside S is lost is o(2^(−d)). Indeed the three-copy inequality ∑ u_i^(1/3) ≤ d/p₀ for p₀=1−2^(−1/3) bounds it by (d/p₀)^3/(2s²).

For a fair set Z outside S say i ∈ S is active if Z contains one of the witnesses of i lying entirely outside S. Activation events are increasing and each has probability at least

    1 − exp(−(q−s)2^(−d)) ≥ α,      α = 0.462

eventually. They need not be independent. Any specified l of them succeed together with probability at least α^l by positive correlation of increasing events in the independent bits of Z. An active label survives whenever selected, regardless of the choices inside S.

We work first on U=S and then on U=S−i with one member i of S fixed present. In the first case put J=∅ and in the second J={i}. For X ⊆ U let

    H₀(X) = H(X ∪ J) ∩ U,      L(X) = X ∖ H₀(X),
    K_Z(X) = H(X ∪ J ∪ Z) ∩ U.

The map H₀ has loss at most d. Our first goal is a lower bound on

    F = 2^(−|U|) E_Z |im K_Z|.

## Recovering the input

Fix P ⊆ U. For each X ⊆ U set R=P ∖ H₀(X ∪ P). We count X whenever the following labels are all active.

    (L(X) ∖ R) ∪ (R ∖ X).                                             (1)

For fixed Z, X is recoverable from K_Z(X) among the counted inputs. Outside P every selected bit survives by (1) and monotonicity. We therefore know X ∪ P, hence R. Outside R again every selected bit survives. In R an active bit is seen exactly when present. An inactive bit of R must be present by (1). Thus the counted traces are distinct.

Take X fair on U. Since L(X) ∩ R = X ∩ R by monotonicity, the size of (1) is |L(X)|+|R|−2|X ∩ R|. Hence for every fixed P

    F ≥ E_X α^(|L(X)|+|R|−2|X ∩ R|) ≥ α^d E_X C^|R|,
    C = (α+1/α)/2.

The last step uses |L(X)|≤d, then averages the fair bits of R after fixing X ∖ P. Taking P empty in the first estimate also gives F ≥ E_X α^|L(X)|.

## Choosing the set P

Allow a different probability at each label. Use natural logarithms and set a=−ln α.

For product probabilities v=(v_i) on U, put u_i(v) equal to the probability H₀ discards i when i is forced present and all other bits have probabilities v. The losses satisfy

    ∑ (1−√(1−v_i)) √u_i(v) ≤ d.

Indeed take two independent copies with bit probabilities 1−√(1−v_i). Their union has law v. If i is lost upon forcing it on the union it is lost upon forcing it on each copy, by monotonicity. Thus the forced loss probability on one copy is at least √u_i(v). Multiply by the inclusion probability of i and sum.

Choose w_i in [1/2,1). Form P from independent bits of probabilities 2w_i−1, independently of fair X. Conditional on Y=X∪P, each i∈Y is independently in P with probability 2−1/w_i. Since R=P ∩ L(Y), recovery gives

    F ≥ E_{1/2} exp(−a |L|),
    F ≥ exp(−ad) E_w exp(∑_{i∈L} b(w_i)),
    b(w) = ln(1+(C−1)(2−1/w)).

Compare both to the same product law v by Jensen. For λ>0 the weighted sum gives

    −(1+λ) ln F ≤ λad + ∑ G(u_i(v),v_i,w_i),
    G(u,v,w) = D(v‖1/2)+λ D(v‖w)+vu(a−λ b(w)),

where D is binary relative entropy in nats. Here D(v‖w)=v ln(v/w)+(1−v)ln((1−v)/(1−w)). Indeed ln E_w exp(f) ≥ E_v f − ∑ D(v_i‖w_i) by putting the probability ratio inside the expectation under v and applying Jensen. The loss probability at i under v is v_i u_i(v).

Thus any continuous functions f,g into [1/2,1), with v=f(u), w=g(u) satisfying

    G(u,v,w) ≤ B (1−√(1−v)) √u          for 0≤u≤1

give −ln F ≤ (λa+B)d/(1+λ). In fact the map v ↦ (f(u_i(v)))_i is continuous on the cube [0,1]^U since the forced probabilities are polynomials. Brouwer gives a fixed point. Use w_i=g(u_i(v)), sum and apply the two-copy bound above.

### Explicit constants

Take λ=4.5, B=0.336, z=min(u,1/4), v=1/2+0.6z, w=1/2+0.7z. The final exponent satisfies

    (λa+B)/(1+λ) < (4.5·0.7722+0.336)/5.5 < 0.693 < ln 2.

Here is a rational certificate of the one-variable inequality. First a<0.7722 and C−1>c=0.31325. Write r=0.616 and J=1+1.4(1+c)z. We have

    G(u,v,w) ≤ 0.8345 z² + vu(0.7722−12.6 c z/J),
    0.336 (1−√(1−v)) √u ≥ 0.336 (2r−r²−1+v) √u/(2r).

For the second line use 2r√(1−v)≤r²+1−v. For the first use ln(1+x)≥2x/(2+x) at x=c(2−1/w). Also D(v‖w)≤(v−w)²/(2w(1−w))≤2.28(v−w)² by Taylor on [1/2,0.675]. For y=v−1/2≤0.15, expansion gives

    D(v‖1/2) = ∑_{j≥1} (2y)^(2j)/(2j(2j−1))
             ≤ 2y² + 4y⁴/(3(1−4y²)) ≤ 2.033 y².

Now 2.033·0.6² + 4.5·2.28·0.1² = 0.83448. To compare the resulting two lines on 0<u≤1/4, put x=√u. Subtract the upper bound from the lower and multiply by J/x. This is

    P(x) = 33051/343750 − 0.3861x + 0.3404099376x² − 0.034209155x³
           + (330939/1100000)x⁴ − 0.017936961x⁵.

P''>0.53 on [0,1/2] just by dropping the positive quadratic term and bounding the negative terms at 1/2. Direct evaluation gives P(0.445)>0.00021 and −0.001<P'(0.445)<0, so the tangent there is positive throughout. The case u=0 is immediate. On [1/4,1] the upper bound is affine and the lower concave. The remaining endpoint u=1 gives upper <0.115 and lower >0.137.

The two exponential comparisons used here, exp(0.62)>1/(1−α) and exp(0.7722)>1/α, already hold with Taylor sums through degree 9. The [rational checks](../results/omission_rank_matching.py) verify these comparisons. An earlier choice with equal probabilities on the 8d worst labels sufficed at 0.64·2^d.

## Returning to the original map

Each lower bound on F above is obtained by counting traces at fixed Z. On inputs losing no outside label, different Z have disjoint outputs, since Z is visible in full. Discarding every input that loses an outside label costs at most o(2^(m−d)) outputs in this count. With U=S we get at least

    2^m exp(−0.693d) − o(2^(m−d))

outputs, proving the total count.

For a chosen label outside S, require it in Z. For a chosen i inside S use U=S−i and require i active, with i already present in J. In either case impose the extra requirement **in the probability of (1)**. Positive correlation multiplies each lower bound by at least 1/2 or α, respectively. Apply the two expectation estimates to the same constrained mean divided by this factor. In the latter case there are also half as many unrestricted input bits because i is fixed. Thus for either location we count at least

    (α/2) 2^m exp(−0.693d) − o(2^(m−d))

outputs containing the designated label. This eventually exceeds 2^(k−1).

## Quadratically many witnesses under a smaller-size premise

Suppose d is sufficiently large and every label has q≥256d² disjoint witnesses of size d for an increasing contraction H on m labels losing at most d. Put

    s_j=min(128d²·2^j,6d³),    J=first index reaching 6d³,    a=a_d(s_J).

Here [a_d(n)](2026-12-14-omission-density.md) is the least image size divided by 2^(n−d) on n labels for loss at most d, **without** any witness assumption. Adding fair identity coordinates shows a_d is nonincreasing. In particular 0<a≤1, since deleting a fixed d-set attains one. Then

    |im H|/2^(m−d)>a.

At least m−s_J labels occur in more than a·2^(m−d−1) outputs each. In particular if the unrestricted bound at loss d holds on s_J labels we have strict surplus. Since m≥256d³+1>s_J this applies at any first failing rank, excluding these matchings there. Below we also deal with a smallest single-winner failure by number of labels, a different minimality premise.

### The nested cores

Order labels by decreasing forced fair loss probability u_i for H. Let S_j be the first s_j, and S_{J+1}=V. Put h_j=⌊s_j/(4d)⌋, ε_j=s_j·2^(−h_j−1). The h-copy inequality gives

    ∑ u_i^(1/h) ≤ d/(1−2^(−1/h)) ≤ 2dh.

The second inequality follows from 1−2^(−x)≥x/2 for 0≤x≤1 by concavity. At h=h_j each h-th root outside S_j is at most 1/2, hence the chance of losing any selected outside label is at most ε_j under a fair input.

For j≤J and Z outside S_j let f_j(Z) be the normalized image of X ↦ H(X∪Z)∩S_j, X⊆S_j, dividing by 2^(s_j−d) there. Always f_j(Z)≥a by monotonicity of a_d in the dimension. For j=J+1 take f_{J+1}(∅)=|im H|/2^(m−d), without presuming any bound there.

### Ordering the innermost core

Order S₀ backwards. When b>4d labels remain, restrict H to inputs on those b labels. Remove a label with the smallest forced loss probability there, giving it position b. The h-copy estimate at h=⌊b/(4d)⌋ shows its loss probability is at most (2dh/b)^h≤2^(−h). Probabilities here are recomputed on every restriction. From the last 4d labels, remove any survivor on the entire remaining set while more than d remain. Place these removals at positions 4d down through d+1. The first d positions are seeds.

Suppose Z outside S₀ contains one outside witness for each seed. Then each selected seed survives unconditionally. On X⊆S₀ reveal input bits in order. Split on each seed. For any later label split if it survives when added to the previously selected prefix, ignoring Z. Otherwise stop. Every split bit is readable on the output, since it survives whenever selected. Thus different leaves have disjoint traces. At a stopped leaf with b bits free, projecting away the prefix gives at least a·2^(b−d) outputs by the smaller-size bound, using one output if b<d. Every fully completed leaf gives one distinct output.

At least a fraction 2^(−12d) of fair inputs complete. Require all first 4d bits present. The first 4d tests then succeed. Each subsequent test succeeds with probability at least 1−2^(−⌊b/(4d)⌋) at position b before conditioning, and these tests are increasing events of the raw fair bits, whether or not reached. Positive correlation gives the product lower bound. Its base-two logarithm on the later positions is at least −2∑_{b>4d} 2^(−⌊b/(4d)⌋)≥−8d, by log₂(1−x)≥−2x for 0≤x≤1/2. The fully completed leaves therefore give

    f₀(Z) ≥ a+(2^d−a)2^(−12d).

### Choosing the seed witnesses

For each seed choose independently one of 128d² disjoint witnesses wholly outside S₀. That many exist by the hypothesis and the size of S₀. Let W be their union. There is a choice with

    |W ∩ S_{j+1}| ≤ h_j/4    (0≤j<J).

Indeed for j<J, bound this intersection by the sum of the d separate intersection sizes. Divide each by d, obtaining independent variables in [0,1] with total mean at most s_{j+1}/(128d²)≤2^(j+1) by disjointness within each family. The exponential moment at 1 is bounded by exp((e−1)2^(j+1)) using convexity on [0,1]. The threshold h_j/(4d)=4·2^(j+1) thus fails with probability at most exp(−2·2^(j+1)). The sum over j is below one. At j=J use |W|≤d² and h_J=⌊3d²/2⌋.

### Charging the errors at the right scale

Write F_j for the mean of f_j(Z) over fair outside inputs conditioned to contain W∖S_j. At j=J+1 this is the target count. Put b_j=|W∩(S_{j+1}∖S_j)|. Then

    F_{j+1} ≥ a + 2^(−b_j)(F_j−a) − 2^d ε_j.

In fact in the conditional experiment for level j+1, average over the fresh fair bits in S_{j+1}∖S_j as well. With probability 2^(−b_j) all the extra required bits occur, giving conditional mean F_j. Otherwise f_j≥a. To add counts from different choices of the fresh bits, remove inputs losing a selected fresh bit. These bits are then visible in full. The probability of any such loss is at most ε_j, since conditioning on required bits strictly outside S_{j+1} can only help a fresh bit survive. The normalization costs the indicated factor 2^d.

Iterating and using W∩S₀=∅ gives

    F_{J+1} ≥ a + 2^(−|W|)[ (2^d−a)2^(−12d)
                            − 2^d ∑_{j=0}^J ε_j·2^|W∩S_{j+1}| ].

The sum is at most ∑_{j<J} s_j 2^(−3h_j/4−1) + 6d³·2^(−d²/2) = O(d³ log d·2^(−24d)). This proves strict gain. For a designated outside label i∉S_J, require i present in all conditional means up to J. On the final step restrict to i present and normalize its output occurrence count by 2^(m−d−1). The chance that all extra required bits occur can only increase. More precisely use the exact conditional factor 2^(−b_J+1_{i∈W}) instead of 2^(−b_J). Fresh loss error at most doubles. The bracket still stays positive. Indeed every partial sum of the error terms is small enough, so at each stage the conditional average exceeds a.

An earlier estimate used one set of size about e·d³ to absorb the entire cost 2^(−|W|). Taking the loss errors in stages avoids this requirement on the number of disjoint witnesses. The premise on unrestricted smaller sizes remains.

### A smaller single-winner table

If any unrestricted contraction fails on n labels for sufficiently large n, of rank r=n−d′, a union of single winners fails on **at most 35n labels**. Use n+r dummy labels, 32n fresh labels and loss allowance 2n. Thus the new rank is r+32n. For each old input X with nonempty output, colour the (2n+1−|X|)-sets of fresh labels by its surviving labels. Require every 4n-set to contain every colour for this X. Since the set size is between n+1 and 2n, within a given 4n-set there are at least 2^n candidates by taking one from each of disjoint pairs. Independent uniform colours miss some test with probability at most n·2^(33n)exp(−2^n/n), below one eventually.

On a (2n+1)-set with no fresh labels choose an old survivor, available since at least n+1−r=d′+1 old labels are present. On a set with no dummies and a nonempty old output use the assigned colour of the fresh part. In all remaining cases choose a fresh label. By monotonicity, every old winner survives in the old map on the old part of the full input. As soon as 4n or more fresh labels occur that entire value is recovered. No dummy wins.

For N old outputs, the new count is therefore at most

    N·2^(32n) + 2^n·24^(4n) < (N+1)·2^(32n),

since if fewer than 4n fresh labels are present the fresh output is among at most (3·32n/(4n))^(4n) choices. Thus N<2^r gives a single-winner failure, as claimed.

Consequently a single-winner failure on the fewest possible labels, for large d, must have some label with **fewer** than 256d² disjoint witnesses. Otherwise m≥256d³+1>35s_J, so by minimality there is no unrestricted failure on s_J labels at loss d. Then a=1 in the preceding proof (the projection deleting a fixed d-set attains one), which is impossible. This does not contradict the all-rank reduction to large matchings. That construction changes the number of labels and need not preserve minimality.

## Evidence and limits

Run `python3 results/omission_rank_matching.py` with Python 3.11 or later. The direct test checks recoverability against all possible choices of output in the allowed interval on small examples. It also checks the constants with integer and rational arithmetic. On all 216 increasing contractions on three labels, the program tests a single step of the nested count for all nested sets, choices of required bits and optional marked bits, using actual projected image counts and exact discard probabilities. [Output](../results/omission_rank_matching.txt). There is no solver, seed or timeout. The argument is on paper. No claim of an optimal constant is made.

Can the activation probability be allowed to tend to zero by a different recovery rule? A bound of 2^(k−o(d)) on the total number of outputs under the restrictions of the [winner test](2026-12-14-omission-winners.md) would suffice. The full conjecture is open.
