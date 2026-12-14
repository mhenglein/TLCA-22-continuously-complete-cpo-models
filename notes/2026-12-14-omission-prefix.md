# Finding a frequent label by a random order

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proof

The [three-swap test](2026-12-14-omission-local.md) obtains a whole common minimal row. For just one frequent label, the tested outputs can be smaller. A random order lets different projections contribute to the count with different losses.

Let H be an increasing contraction of loss at most d on m=k+d labels, k≥1. Reset through size d. Put h=d+1. Fix U of size h, B=V−U of size n=k−1. Fix 1≤e<h. Suppose that on the h-sets T differing from U by at most e+1 swaps,

    H(T)⊆U implies |H(T)|≥h−e.

Write a₁=1/2, a₂=1/8, a₃=1/32, a₄=1/512, and for j≥5 take aⱼ=2^(−j−2.5(j−1)). Define

    L(h,e)=min_{1≤j≤e} aⱼ binom(h,j)/binom(e,j).

**Theorem.** Either H(U) itself is contained in 2^n distinct large rows, or at least L(h,e)·2^n distinct large rows each contain at least h−e members of U. Consequently if L(h,e)≥h/(h−e), some label in U occurs in 2^(k−1) distinct large rows. If this hypothesis holds for every U then at least k labels do so.

In particular at e=3 (threshold d−2) this works for h≥9, i.e. d≥8. The three terms are h/6, h(h−1)/48 and h(h−1)(h−2)/192. At h=9 each is at least 3/2. In general h≥2^(7/2)e suffices, since binom(h,j)/binom(e,j)≥(h/e)^j. Under the corresponding **global** size assumption, |H(T)|≥h−e on every h-set, one obtains the full count 2^k as well, inducting on k after deleting a frequent label. This does not need a product argument.

## The cost of requiring an empty set

For any increasing contraction F of loss at most j with an empty j-set P (that is, F(P)=∅), at least an aⱼ fraction of the cube is attained as distinct output values on inputs containing **some** empty j-set.

Here is a variant of the [empty-set induction](2026-12-14-omission-closure.md#counting-just-the-inputs-containing-an-empty-d-set). More generally, if c is a uniform lower bound on the image fraction at loss j−1, we may take aⱼ=2^(−j)c. Prove this by induction on ground size. Project to the complement of P with P fixed present. If this projection has no empty j-set then its loss is at most j−1, giving the claim immediately. Otherwise it has an empty j-set Q, which remains empty after fixing any J⊆P in place of P and projecting to the same complement. Recurse separately on these 2^j projections. For each projected witness the input outside P contains some empty j-set D of the corresponding projection. Thus F(J+D)⊆J, which by loss j means F(J+D)=J. Also F(D)=∅ by monotonicity and contraction. All selected members of J survive and distinguish these branches, and every witness contains an original empty j-set. This proves the induction.

The same proof gives the analogous statement for interval packings whenever the starting c is a packing bound. Take c=1, 1/2, 1/4 for losses zero, [one](../research/claims/C016.md), [two](2026-12-14-omission-tree.md). This gives a₁,a₂,a₃ above. In particular 1/32 is also an unrestricted bound at loss three, as without an empty triple the loss is at most two. This yields the improved a₄. For general j use [C031](../research/claims/C031.md) at loss j−1 for the actual image.

## Charging rows to the first equality

For I⊆U with |I|≤e write

    K_I(S)=H((U−I)∪S)∩B,       S⊆B,

and let l(I) be its maximum loss. We have l(I)≤e. Indeed if e+1 selected members of B are lost, shrink to these e+1 and h−e−1 members of U−I, giving a tested h-set contradicting the local premise. The function l increases weakly under inclusion of I, by monotonicity. If l(∅)=0 then all H(U∪S) read S in full, giving the first alternative.

Suppose l(∅)>0. In a uniformly random order of U stop at the first prefix I of size j with l(I)=j. Such a prefix is reached by j=e, since l(I)−|I| starts positive, ends nonpositive and can only decrease by one at a time. For any I with l(I)=|I|=j, let p_I be the fraction of the orders of I avoiding equality at all shorter prefixes. The stop probability at I is p_I/binom(h,j).

For each such I the projection K_I has some empty j-set, since any set of lost labels has empty output. Select aⱼ·2^n or more distinct projected rows at inputs containing an empty j-set D of K_I. They lift to as many distinct large H rows. Indeed (U−I)∪D is a tested h-set whose output lies in U−I. Thus each lift misses precisely a set W of U labels satisfying

    I⊆W,       |W|≤e.

Charge each such lift weight p_I/binom(e,j). Every fixed row receives at most one unit of charge. Enlarge its W to any e-set W' of U. On a random ordering of W' the probabilities of stopping at the various I⊆W are exactly the stated weights, since only orders inside the prefix matter. The stopping events are disjoint.

Summing the charges gives at least

    2^n ∑_I [ p_I/binom(h,|I|) ] · a_|I| binom(h,|I|)/binom(e,|I|)
    ≥ 2^n L(h,e).

All charged rows contain at least h−e members of U. Averaging proves the claimed frequency.

## At a first failure

At a least rank k admitting a failure of the full count over arbitrary losses, one can take c=2^(−j+1) throughout the empty-set induction here, since all those maps have at most n=k−1 labels. If j−1 exceeds the number of labels the trivial one output suffices. Hence aⱼ=2^(1−2j) is available, and h≥4e implies L(h,e)≥2. Thus every h-set in such a failure must admit a tested h-set violating the local premise when e=⌊h/4⌋≥1. In particular, in any prospective proof by rank induction the local threshold 3h/4 suffices up to rounding. Indeed, deleting a frequent label supplies 2^(k−1) further values without it by the lower-rank hypothesis.

## Different sizes at different stopping times

One can use the same argument without any initial size assumption by setting e=h−1. In this case use only prefixes I that can occur as a first stop. The equality l(I)=j has a direct interpretation. On fixing U−I present, j is the largest possible number of simultaneously lost labels of B. Equivalently there is a j-set D⊆B with H((U−I)∪D)⊆U, and no such (j+1)-set.

For each such I let b(I) be the largest number of missing U labels in the outputs on these j-set witnesses D. Thus j≤b(I)≤h−1. In the theorem, replace the factor L(h,e)(h−e)/h in the lower bound for frequency relative to 2^n by

    ∑_I p_I a_j (h−b(I)) / (h binom(b(I),j)),       j=|I|.

To verify this, charge a lifted row missing W⊆U by p_I/binom(|W|,j). The total on any row is at most one by taking a random ordering of W itself. Even when the order ends before equality, all the listed stopping events are disjoint. Since |W|≤b(I), summing each charge times (h−|W|)/h and using the empty-set bound proves the formula. If the initial loss is zero we again have H(U) itself contained in 2^n rows.

In particular a failure at the first rank would require **for every U** some possible first stopping prefix and some j-set witness there with b missing U labels such that

    2^(1−2j) (h−b) binom(h,j) < h binom(b,j).

Otherwise the lower bound would be at least one by summing the stopping probabilities. At j=1 this requires b>h/3. As j increases the permitted b can differ, and the average test also uses how likely the different prefixes are. A small row on an arbitrary nearby input alone does not ensure this obstruction.

## How freely can the loss change?

Even with h fixed one can prescribe very different stopping patterns. Let ℓ be any increasing integer function of I⊆U with 0≤ℓ(I)≤min(n,h−1). Put H=∅ on inputs smaller than h. Otherwise on (U−I)∪S, with S⊆B, return all of U−I and return S as well exactly when |S|>ℓ(I). The map is increasing, since adjoining labels can only decrease the cutoff. It is nonempty on every h-set. On fixing U−I, the projected loss is exactly max(ℓ(I), min(n,|I|−1)), as is seen by taking |S| below the first nonempty projected layer. Thus the first stopping rule starting with ℓ(∅)>0 is unchanged if one replaces ℓ with the actual losses. Indeed at all proper prefixes before stopping ℓ(I)>|I|, and at the stop it equals |I|. At the first large layer one can shrink any nonempty answer contained in U to a singleton inside that answer without affecting the losses on B. This gives the same stopping distribution but can greatly reduce the bound involving b(I). These choices only prescribe the stopping pattern. For example when n>h, fixing all of B exposes every U trace, even after the change on the first large layer.

## Checks and limits

[Direct controls](../results/omission_rank_prefix.py) · [Transcript](../results/omission_rank_prefix.txt). Run `python3 -B results/omission_rank_prefix.py` with Python 3.11 or later and assertions enabled. The controls use 320 tables with h=3 through 7, n=4, seed 1741215, alternating between the two versions of this construction. At j=4 the four-label projection itself gives an empty set, so one can use 1/16 in this check. They compute all actual outputs at the chosen inputs, use direct orders to test the stopping distribution in small dimensions and compare exact rational lower bounds to the true mean frequency inside U. For a fixed e the simple sufficient threshold can be computed with squared rational comparisons. All 64 seven-label U cases had four possible stopping sizes each. A failure to certify frequency is inconclusive.

**Open.** Can the order be chosen or the cost of lifting reduced so as to cover small outputs inside U? A first failure would have all singletons when the ground size is also minimized. None of these lower bounds excludes that case.
