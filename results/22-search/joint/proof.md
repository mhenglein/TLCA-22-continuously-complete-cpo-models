# Excluding 58 by counting pair values inside local triples

13 December 2026 · [#97](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/97) · base 54b95c3a7aa0885797205300472f3adf0bdb8a12

**Claim.** Let V be finite with m ≥ 6 elements. Let C be monotone for inclusion on all S ⊆ V with |S| < 6 and satisfy S ⊆ C(S) ⊊ V. Then C takes at least 59 values.

This is a paper proof with finite integer arithmetic. Under the [C017 hypotheses](../../../research/claims/C017.md), it gives R(31) ⇒ R(58) by [rank-six extraction](../../../standalone/EndpointBound.lean#L59). Indeed a missing continuous self-map with at most 58 values gives a reduced table. At each subset of labels record the labels whose atoms lie below its value. This gives such a C with at most 58 outputs by the table axioms. In particular a first failure of size 58 under R(2) is impossible. Neither a converse realization nor a SAT status enters the proof.

## What we use from the previous proof

Choose a counterexample with least m at budget 58. Use [#91, reductions through four outside partners](../../../notes/22-search.md) and [C017 §§3–5](../../../research/claims/C017.tex). We repeat the needed facts here. The new scan covers 8–15, so no earlier residual arithmetic is needed.

* An absent coatom would allow deletion of its missing label and intersection of all remaining outputs with the coatom. Apply this minimality test also to S ↦ {j : C({j}) ⊆ C(S)}, which has no more values. Each coatom of this new image forces the identical original coatom. Thus every singleton input has its exact value and the empty input returns empty. These are conditional reductions. C016 and C017 give 8 ≤ m ≤ 15. The unconditional cap is |C(S)| ≤ m−6+|S|.
* Put b=m−4. Call a pair output maximal if it has size b. Each maximal output has at most b−2 actual endpoints by the C017 grouping lemma, since we are below 63. Endpoints are the union of pairs giving that output.
* At label i select a minimum cover of V by distinct incident pair outputs, keeping one partner per selected value. Write r for its size, at least five. The local values on nonempty subsets of the retained partners are obtained by adjoining i before applying C. The selected atoms (local singleton values) form an antichain since each has a private element. The global coatoms missing these private elements give local reduction.
* If any maximal pair value occurs at i, choose one such B and the pairs with the four partners outside B. These are five distinct values covering V by the triple cap. At most four are maximal by the four-outside-partners argument. In particular **if there is a unique maximal value globally, select it at every actual endpoint**. For r ≥ 7 every incident value has size at most b−2, since a pair value plus one partner per outside label gives a cover.
* Count each distinct local output once per label. The short count on inputs of local sizes 1–2 is at least 15. The long count on sizes 1–3 is at least 25 for r=5 or 6 (exact local supports at five, at least 26 at six), and at least 24 otherwise. Let h count the labels with r ≥ 7.

Let M,L count distinct maximal and other pair outputs respectively. Put E equal to the sum of b−1−|D| over the L other outputs D. The total C017 weight is Z=M+2L+E. The number of distinct global values attained on sizes 2–3 is P, and on sizes 2–4 is N ≤ 57−2m after removing all 2m+1 actual image values given by empty, singletons and coatoms. The usual incidence bounds are

    (m−3)P ≥ 15m+Z
    (m−2)(57−2m) ≥ 25m−h+Z+P+loss.

Here loss may include any incidences (i,D) where D is a **pair output**, i belongs to D and D does not occur in the local long count at i. Indeed for the long count each global value starts with capacity m−2, loses one if in P, and a further b+1−|D| if a pair output. That leaves exactly |D| positions for that pair output. This handles overlaps without assuming distinct sizes yield different values.

## The joint constraint

Of the M maximal outputs, let c count those never attained on a local input of size two or three at any label. Each contributes at least two losses since it can occur only as a selected atom, at an actual endpoint.

Among the remaining M−c take a B selected as an atom at as many labels as possible, say t. If there are none put t=0. Otherwise at some label a local input of size two or three gives B. Two of its distinct selected atoms D,F lie strictly inside B by monotonicity and the antichain property.

At every label j selecting B, **D cannot occur anywhere in the local long count**. A nonempty input giving D would have a selected atom contained in D, hence strictly below B. The same holds for F. Among the t labels at least t−(b−|D|) belong to D, and likewise for F. Adding gives at least

    w = max(0, 2t−2−E)

unused incidences. We use just this one B. D and F are distinct nonmaximal values, so these losses are disjoint from those for the c maximal outputs. This proves loss ≥ 2c+w. The same w positions are also unavailable for selecting nonmaximal atoms. This is a separate bound on selection capacity, with no second subtraction from the long count.

There are at least 5m+2h selections in total. At most 4(m−h) are maximal, also at most c(b−2)+(M−c)t by the endpoint bound. Nonmaximal values offer at most L(b−1)−E−w positions. Finally 7h ≤ E(b−2) since each value selected at a high label contributes at least one to E and offers at most b−2 positions. Thus

    5m+2h ≤ min(4(m−h), c(b−2)+(M−c)t) + L(b−1)−E−w.

## Finite arithmetic and the two cases

[count.py](../../../experiments/22-search/joint/count.py) loops over 0 ≤ h ≤ m and Z from zero to the long bound with P and loss omitted. It takes the least integer P allowed by the short bound. It splits Z into M+2L+E in every nonnegative way and takes 0 ≤ c ≤ M, 0 ≤ t ≤ b−2 with t=0 if M=c. The [surviving tuples](count.txt) in order (h,Z,M,L,E,c,t) all have m=10, h=E=c=0 and L=10.

1. M=1, t=0 or 1. The unique maximal value is selected at both endpoints of a pair giving it, so t ≥ 2. Impossible.
2. M=0. There are ten distinct five-element pair values. The 50 required selections exhaust all 50 positions. Each label selects exactly five values and every value is selected at every label it contains. If two values intersect at i they come from pairs with common endpoint i. Their union lies in a triple output, of size at most seven. Hence their intersection has size at least three. A five-set has a unique disjoint five-set on ten labels, so at most five of the 45 unordered pairs are disjoint. The sum of intersection sizes is at least 3 × 40 = 120. Counting at labels gives exactly 10 × binom(5,2) = 100. Impossible.

## Replay

Run from the repository root with Python 3.12, standard library only.

```
python3 experiments/22-search/joint/count.py | diff - results/22-search/joint/count.txt
python3 experiments/22-search/joint/check.py | diff - results/22-search/joint/check.txt
```

[check.py](../../../experiments/22-search/joint/check.py) checks a second relaxation by enumerating the multiset of nonmaximal weights, the number of maximal values, actual maximal selections a, and number r of maximal values counted on larger inputs (here r=M−c). Its weight ceiling follows by eliminating P with only 24 long incidences per label. It bounds h above by the available small supports and selection capacity, allowing more high labels when rounding. At least one of r values needs at least ceil(max(0,a−c(b−2))/r) selections if r>0. The two smallest available supports give a lower bound on lost positions inside it. The script tests the long and short inequalities together with the most favorable allowed h. [Results](check.txt) list M, sorted nonmaximal sizes in descending order, a, r and the allowed upper estimate for h. Both implementations leave the same contradictions.

The remaining interval is 59–62. No Lean verification or claim about all ranks is made here. The next question is how losses from several maximal outputs overlap at the same smaller value.
