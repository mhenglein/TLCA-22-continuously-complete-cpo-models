# Two ways to retain enough values after projection

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs

Let H be increasing on all subsets of m labels V with H(X)⊆X and |X∖H(X)|≤d. Write k=m−d. Say P is good if every j outside P survives on P+j. A first failing rank k, on the fewest labels at that rank, has a stronger obstruction than the absence of good (d+1)-sets in [C020](../research/claims/C020.md). Starting with **any** (d+1)-set, repeatedly choose a (d+1)-set within the current set and add an outside label failing to survive on addition to it. Every maximal sequence reaches V.

## Interior values by compressing singleton outputs

Let C be an increasing assignment on all subsets X of a finite set B with |X|≤s, such that X⊆C(X)⊊B. Here s≥2. Let N count its distinct outputs on |X|≤s−1, including the empty input. Choose one label w for each distinct inclusion-maximal singleton value C({w}) and call this set of labels W, with r=|W|.

The chosen values jointly cover B since every singleton value lies in one of them. Moreover C(∅) is distinct from each chosen value. Otherwise all singleton values are equal to C(∅), contradicting properness. Since s≥2 this gives r≤N−1. For |X|≤s and X⊆W form

    C′(X)={w∈W : C({w})⊆C(X)}.

This increases and contains X. It is proper since the chosen singleton values jointly cover B, so in particular r≥s+1. At |X|≤s−1 the new map takes at most N values. At |X|=s replace each value by a coatom (a subset missing just one member) of W containing it. This preserves monotonicity and properness and uses at most r further values. Consequently if the rank s+1 bound holds on r labels then

    2^(s+1)−1 ≤ N+r ≤ 2N−1,          N≥2^s.

This modifies the coatom argument of C020 Lemma 5.2 by compressing its ground set before paying for the maximal layer. It uses no assumption that the singleton values are distinct in the original ground set. It fails at s=1, when the counted inputs need not include singletons.

## A closure requirement on any minimal failure

Let H be an increasing contraction losing at most d on V of size m, k=m−d, with fewer than 2^k distinct outputs. Suppose k is the first failing rank and m the fewest labels at that rank. Then every B⊊V of size b≥d+1 contains a (d+1)-set T such that some j∉B fails to survive on T+j.

For b=d+1 this is the absence of a good (d+1)-set, as in C020. Namely fixing B gives 2^(m−b) distinct outputs containing any v∈H(B) if all outsiders survive on addition. Deleting v gives at least as many further outputs avoiding it by the rank k−1 bound.

For b≥d+2 suppose instead all outsiders survive on addition to every (d+1)-set in B. Fix Z⊆V∖B and put

    L(X)=H(X∪Z)∩B      for X⊆B,      s=b−d.

Every X of size at least d+1 gives outside trace exactly Z. If L has an empty d-set P, the same holds at P since all d losses are used inside P. Resetting L to empty through size d and applying the rank s bound gives at least 2^s−1 distinct nonempty large-input values. The empty trace at P supplies one more.

Otherwise L loses at most d−1, since the lost labels of any input have empty image by monotonicity and contraction. Apply the interior argument to C(X)=B∖L(B∖X) on |X|≤s. Its N counts exactly the distinct large-input values of L. The needed rank s+1 bound on r≤b labels is available since s+1≤k and r≤b<m. Thus N≥2^s.

In either case at least 2^s distinct H-outputs have outside trace Z. Summing over all Z contradicts failure.

At d=2 we only need m minimal among failures at loss at most two. The first case with an empty pair and the case b=3 use smaller ground sets with loss two. In the interior argument the rank s+1 map on r labels has loss r−(s+1)≤b−(s+1)=1, covered by C016 (or the identity case). Thus starting with any triple and repeatedly adjoining any failed outsider of some current triple must eventually reach V. If this process ever stopped at a proper B it would contradict the assertion. The same conclusion holds starting from any (d+1)-set in the all-ranks version.

## Further surplus under the same lower-rank premises

One elementary strengthening does not need the incidence calculations of C020. If s≥3, fix w in W. The compressed assignment satisfies C′(∅)=∅ and C′({x})={x} for x∈W by maximality and distinctness. On W−w take the assignment X↦C′(X+w)−w, now of rank s. The same interior lemma at s−1 shows that at least 2^(s−1) interior values contain w. The empty value and r−1 other singleton values supply r further ones. Thus N≥r+2^(s−1). Combining with N+r≥2^(s+1)−1 gives

    N ≥ 5·2^(s−2)   (s≥3).

Recursing gives N≥f_s for f_2=4 and f_s=⌈(2^(s+1)−1+f_(s−1))/2⌉. Every intermediate premise is available at a first failing rank on the fewest labels, or at loss two on the fewest labels since each compressed map in this argument has loss at most one.

A further numerical improvement follows directly from the first inequality of C020 Theorem 5.1. For s≥3, take K=2^s and apply its incidence proof on W, with m there equal to r. Its use of minimality was only to obtain the empty and singleton values, and the coatoms for the full count. Here C′ has the required empty and singleton values by construction, and we count only its interior values. All outputs on sizes 2 through s−1 have sizes between 2 and r−2. The same pair cover, rank-s projection and capacity charges therefore give

    N ≥ r+1 + r/(r−2) [K−2+2√(2(r+1)(r−2))−3r].

For the fixed loss-two premise, each rank-s projection in this calculation has at most r−1 labels, thus loss at most r−1−s≤1. With the bound N≥2K−1−r this gives N≥(2−1/(2√2−1))K−O(1). For example √((r+1)(r−2))≥r−2 and K≥0 show the displayed incidence bound is at least K+(2√2−2)r−15 for r≥4. The larger count applies in the no-empty-d-set case only.

## Counting just the inputs containing an empty d-set

Call P empty for H if H(P)=∅. Let U(H) consist of inputs containing an empty d-set and u(H)=|H[U(H)]|. The significance of u is that after projecting with some coordinates fixed present, every output counted by u lifts with all those coordinates still present. Indeed on an empty d-set of the projection the d losses are exhausted. The extra labels survive there and on every larger input.

Suppose d≥1. Let a be any number in [0,1] such that every increasing contraction on h labels losing at most d−1 has at least a·2^(h−d+1) outputs for 0≤h≤m−d. For instance one can take the unrestricted minimum in dimension m−d capped at one, by adjoining identity coordinates. Then

    U(H) nonempty   implies   u(H) ≥ a·2^(m−2d+1).                 (1)

For loss two [C016](../research/claims/C016.md) gives a=1. This assumption on smaller loss is all that is needed. At a first failing rank the same a works whenever the smaller dimensions require only ranks below k, in particular when d≥2.

**Proof.** Induct on m for fixed d with the same a. Choose an empty d-set P. Project onto V∖P with P present. If this projection has no empty d-set it loses at most d−1, as the lost labels have empty image. All these inputs are in U(H), giving (1).

Otherwise an empty d-set D in that projection satisfies H(P∪D)=P. Hence H(D)=∅ and H(D+x)={x} for any x∈P. For one such x, the restriction with x absent still has D. By induction it gives at least a·2^(m−2d) outputs missing x. In the projection with x present, if any empty d-set remains, apply induction there. Each input counted lifts with x retained, and its empty d-set was empty for H as well. Otherwise the positive projection loses at most d−1. Fix D present too. Its presence forces x to survive. Projecting away D leaves a map on m−1−d labels of loss at most d−1, supplying at least a·2^(m−2d) distinct outputs containing x. This completes the induction. The case requiring the split has m≥2d.

In particular if i survives on a (d+1)-set, then i occurs in at least a·2^(m−2d) outputs. Indeed in the projection fixing i present use (1) if possible. Otherwise fix the other d members of the witness as well, and use the bound for loss d−1.

## Two empty pairs still need not give the full count

At d=2 the factor 1/2 in (1) cannot simply be replaced by 1, even if there are **two disjoint** empty pairs. On six labels use the following map, indexed by the masks 0 through 63 with the singleton masks 1,2,4,8,16,32.

    0,0,0,0,0,1,2,3,0,1,2,3,0,13,14,15,
    0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
    0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
    32,33,34,35,52,53,54,55,40,41,42,43,60,61,62,63.

The empty pairs are 3 and 12. Only 15 outputs have a witness in U(H), against a target of 16. On five labels two intersecting empty pairs, 3 and 5, give 7 against 8 in this example.

    0,0,0,0,0,0,4,5,0,1,2,3,4,5,6,7,
    0,1,2,3,4,5,6,7,16,17,18,19,28,29,30,31.

Each map has twice its target on **all** inputs. These are failures of the proposed strengthening only. They came from varying pair and triple winners and additional survivors by local search. The finite witnesses are checked directly without depending on that search.

## Checks

Run `python3 -B results/omission_rank_closure.py` with Python 3.11 or later and assertions enabled. [Code](../results/omission_rank_closure.py) · [Output](../results/omission_rank_closure.txt). The program checks both witnesses, (1) with a=1, and the interior counts before and after compression on all increasing contractions through four labels. The tests use no solver, seed or timeout. The first test run failed on the identity on three labels because the subset iterator shrank its mask. It now keeps the mask fixed, with a direct comparison against all submasks on each witness. The closure theorem uses smaller-rank or smaller-dimension premises. It does not reduce a failure to the initial (d+1)-set.
