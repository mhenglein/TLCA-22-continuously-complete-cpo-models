# Two direct trace counts and a failed extension

13 December 2026 · [A026](../research/approaches/A026.md) · [C020](../research/claims/C020.pdf) · [First trace](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/102) · [Private labels](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/103)

These preliminary estimates use the assignment and notation of C020. In addition assume exact singletons, the empty output and every coatom. These hypotheses hold after minimizing labels at a failing numerical budget. A trace is the intersection of an output with W. Write T+i for adjoining i. The arguments below count without the smaller-rank theorem.

## Two largest outside partners

Let k ≥ 4. Take B = C({i,j}) of size b = m−k+2. Let X consist of the p ≥ 2 labels x outside B with C({i,x}) of size b. As in Lemma 2.3, all these values have the form H+x for H = B−{h}, the same h. Set W = V∖H. Then |W| = k−1 and W is free.

For every proper T in W, C(T) and C(T+i) have trace T. For the second assertion, bound C(T+i) by the output at (W−{z})+i for each omitted z, as in the lemma. If T meets X then C(T+i) = H∪T by the cap. If h belongs to T, the same value occurs on (T−{h})∪{i,j}. This is a short input, and includes a pair producing B. In either case C(T) is strictly smaller by the cap. For the empty trace and singleton traces, adjoining i gives a second output directly.

Only subsets of W∖(X∪{h}) of size at least two could lack the second output. Put q = k−2−p. There are at most 2^q−1−q such subsets. For the empty trace we have empty and all |H| singletons, adding d = m−k beyond the two already counted. For the full trace we have the |H| coatoms omitting a member of H, adding d beyond one. Thus

    |im C| ≥ 2^k − 1 + 2d − (2^q − 1 − q).

Without all coatoms count C(W) for the full trace and replace 2d by d. The stronger general implication in C020 uses freeness and the preceding rank instead. It needs neither extra normalization.

## Five incident values with singleton private classes

Here k = 6. Assume exactly five distinct pair outputs **contain** i, even counting pairs not through i. They are the five incident values, since at least five are incident. Suppose each has just one label absent from the other four. Use these five private representatives as W. Write H = V∖W. For each x in W, C({i,x}) is the unique incident value containing x. The union of the four other values is V−{x}. Properness forces C((W−{x})+i) = V−{x}.

Thus C(T) and C(T+i) have trace T for every proper subset T of W. They are distinct up to size two. No pair output containing i contains two representatives, by the hypothesis about all pairs. A coincidence for a larger T forces a label of H−{i} to be absent from all the incident values indexed by T. Indeed |C(T)| ≤ d+|T| and |H| = d+1. Each such label belongs to at least two incident values by private uniqueness. It can pay for at most one triple and no quadruple. With e coincidences we get at least 63+2d−e outputs where e ≤ min(d,10). As above the two extra contributions come from the empty and full traces.

## What fails with a double private class

The same charge fails. At m = 8 take i = 0 and the five values 012, 037, 047, 05, 06. A string denotes the set of its digits. The private class of 012 is {1,2}. With W = 13456, the [explicit table](../experiments/22-private/check.py) has just five pair outputs containing 0, exact singletons and all coatoms. On 345, 346, 356, 456 and 3456 the outputs agree with and without 0. There are four triples, more than d = 2, and also a quadruple. The unused representative 2 belongs to a single value. Requiring two occurrences would invalidate the proof.

The table has 130 outputs. It refutes this attempted charge only. The conclusion needed for C020 survives. Choose the last representative by taking a label missed after the other four have been fixed. This proves freeness without counting the coincidences. It only needs five actual incident values. The [direct checks](../results/22-private/controls.txt) include the singleton case, this failure, and a separate table with two largest outside partners. They check all 219 inputs in each table and all inclusions.
