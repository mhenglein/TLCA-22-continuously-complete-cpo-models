# How many labels have to be considered together?

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs

Let H be an increasing contraction on subsets of V with m=|V| and loss |X∖H(X)|≤d, where 1≤d≤m. Put k=m−d and write ↑P for all supersets of P. Use uniform measure unless probabilities are specified. Call S⊆V a core if every outsider i survives in H(R+i) for at least half of R⊆S.

**Theorem.** There exists a core with

    |S| ≤ 4d ⌈log₂(m/d)⌉ + 2d.                                        (1)

The order d log(m/d) is sharp as m/d grows. A core allows one to apply a [count on upward families](2026-12-14-omission-cones.md#question) in |S| variables to the original count in m variables. The same application gives the absolute omission target for **every** label outside S. We specify exactly the local count that is still needed.

## Reduction

Fix any core S, put s=|S| and O=V∖S. For each trace Z⊆O use the following map and family on S.

    K_Z(R) = H(R∪Z) ∩ S,           E_Z = {R : Z⊆H(R∪Z)}.

K_Z loses at most d and E_Z is upward. If K_Z(P)=∅ then

    |E_Z ∩ ↑P| ≥ 2^(s−d).                                               (2)

Indeed on P∪Z at most d−|P| selected outsiders are lost. All the others survive whenever R contains P. For each lost i the chance of survival at R∪Z conditional on P⊆R is at least 1/2, by the core property and monotonicity. The remaining bits are independent, so [positive correlation](2026-12-14-omission-upward.md#an-upward-selector-in-the-second-case) gives conditional probability at least 2^(|P|−d) of joint success. This proves (2).

Here is the local question, stated without reference to a larger map.

> For an increasing contraction K on s labels losing at most d, and an upward E satisfying (2) for every P with K(P)=∅, must |K[E]|≥2^(s−d)?

It is immediate at s≤d since E is nonempty. It follows from the cone inequality (1) of the [cones note](2026-12-14-omission-cones.md#question). It is **open** for general d. The full cube E is allowed, so a universal proof would already settle the image problem. What the reduction gives is a size bound and the option to test only the specific pairs (K_Z,E_Z) at that size.

If the local count holds for these pairs, sum over Z. At inputs from E_Z the outside output is exactly Z. We obtain 2^k distinct outputs or more. For any prescribed i outside S, the traces containing i alone give at least 2^(k−1) distinct outputs containing i, the [absolute omission target](../research/approaches/A040.md#target-and-route). If the full count fails, **every** core therefore supplies a local failure. If the omission count at an outsider fails, there must be such a failure with that outsider in the trace. This does not show that a failure on an arbitrary upward family would refute the model conjecture.

The argument also works with disjoint packings or fractional point covers of [intervals](2026-12-14-omission-layers.md), using the same local hypothesis in the corresponding form. Every lifted interval has a fixed outside trace. For matching on an arbitrary upward family F, use the stronger local cone inequality on E_Z∩F_Z, with F_Z={R:R∪Z∈F}. Indeed

    |E_Z ∩ F_Z ∩ ↑P| ≥ 2^(s−d) Pr(F_Z | P⊆R) ≥ |F_Z|/2^d

by the same positive correlation conditional on P and then monotonicity. Summing gives |H[F]|≥|F|/2^d.

## The size estimate

For i outside the current S let a_i be the probability i is lost on R+i with R uniform in S. Write W=∑ a_i. Start at S=∅, W≤m. If W>0 add a random batch T of outsiders independently with probabilities

    λ_i = min(1, 4d a_i/W).

The expected batch size is at most 4d. The new total W′ satisfies E W′≤W/2. To see this, for fixed T and i not in T, loss at i after sampling on S∪T requires loss on the sampled part of S alone and on the sampled part of T alone. These are independent. After averaging over T, the second part uses product probabilities p_j=λ_j/2. Write u_i for the loss probability at i with i forced and all the other outsiders sampled at these probabilities, taking no labels from S. Then

    E W′ ≤ ∑ (1−λ_i) a_i u_i ≤ (W/(2d)) ∑ p_i u_i ≤ W/2.

Indeed the summand vanishes when λ_i=1, and ∑ p_i u_i is the expected number of lost labels on this product input. At W=0 no further additions are needed.

After L=⌈log₂(m/d)⌉ rounds the expected W is at most d. Include all remaining outsiders with a_i>1/2, at most 2W additional labels. Enlarging the core can only decrease the remaining loss probabilities. The expected total size proves (1).

For a denser eligibility family fix 0<ε≤1/2 and take L=⌈log₂(2m/ε)⌉ rounds. The chance that W>ε is at most 1/2, while the chance the size exceeds 8dL is strictly less than 1/2. We can thus require

    s ≤ 8d⌈log₂(2m/ε)⌉,       |E_Z| ≥ (1−ε)2^s   simultaneously for all Z,   (3)

using a union bound on outside losses. At ε=2^(−d) this is useful even for a dichotomy on unrestricted inputs. If K_Z has at least 2^(s−d+1) outputs, discarding every ineligible input still leaves 2^(s−d). The same conclusion holds if 2^(s−d) outputs occur on inputs containing an empty d-set, since all such inputs are eligible by (2). The same reasoning works for packings by discarding intervals.

For example, if the full count is known in smaller dimensions, then a failure with m>8d⌈log₂(2m·2^d)⌉ must have a projection of at most this size with **all** the following features.

* Its loss is exactly d. At loss at most d−1 the smaller-dimension premise would give the larger count.
* The full image lies in [2^(s−d),2^(s−d+1)).
* The inputs containing an empty d-set give fewer than 2^(s−d) distinct outputs.

These are necessary conditions. The projection itself satisfies the unrestricted count.

## Two applications

At d=1 the local question follows from the [cone bound](2026-12-14-omission-cones.md#applying-the-estimate). At d=2 it also has a positive answer, even for interval packing. Choose pair winners preferring any label surviving on its singleton. Every empty pair belongs to E by (2). If some empty pair has no common victim, [pack on sets containing empty pairs](2026-12-14-omission-tree.md#two-smaller-tree-lemmas). In the other case every empty pair has a common victim among empty singletons, since a singleton survivor always wins against one of these endpoints. Apply the same cone bound. This uses the conditional requirements, since E itself need only have density one quarter.

For the all-ranks question it suffices, for example, to study d=⌈√k⌉ by the [winner reduction](2026-12-14-omission-winners.md#result). Then (1) reduces the count at k to local tests on O(d log d) labels. Even a bound 2^(s−d−o(d)) uniform over those tests suffices, since an unrestricted failure yields a linear deficit in d in the exponent at every large k on the restricted maps. When using (3) instead, ε=d^(−b) for any fixed b>0 still permits s=O(d log d) and makes all eligibility densities tend to one. The projections need not retain the boundary or disjoint witness assumptions of the larger maps.

## Lower bound for core size

Use d disjoint tournaments on n=⌊m/d⌋ vertices each, with leftover labels always visible. In every tournament return the union of all pair winners in the input. This loses at most one label in each, because two lost labels would play each other. An outside vertex i survives on adding it to a random subset of S with probability 1−2^(−h), where h is the number of members of S it beats in its tournament. Thus every outside vertex in a tournament must beat some member of S there.

Take any fixed 0<δ<1 and t=⌊(1−δ)log₂ n⌋. In a uniform random tournament, the probability that some t vertices suffice is at most

    binom(n,t) (1−2^(−t))^(n−t) ≤ exp(t ln n − (n−t)2^(−t)).

The outside vertices use disjoint sets of random edges to these t vertices. The bound tends to zero. Smaller sets could be extended to size t, so copying a tournament with no such t-set requires more than dt labels in the core. This is the standard probabilistic tournament domination argument, with directions reversed. See [Moon, *Topics on Tournaments*, §11](https://mirrors.xmission.com/gutenberg/4/2/8/3/42833/42833-pdf.pdf#page=44). These examples satisfy the image count by products. They obstruct a smaller bound on the size of one core serving every outsider.

## Checks and next question

Run `python3 -B results/omission_rank_small.py` with assertions enabled. [Output](../results/omission_rank_small.txt). The script examines every increasing contraction on one through four labels at its actual maximum loss, all cores and all exterior traces, testing (2) and the local image count on these slices. It also sums the exact random-step probabilities from every starting subset with W>0 of six ordered or nearly regular tournaments on six to eight labels. There is no random search in the check.

Is the local count valid at d=3 if the upward family E contains all empty triples and has density at least 7/8? A counterexample to this local assertion alone would leave the unrestricted count open.
