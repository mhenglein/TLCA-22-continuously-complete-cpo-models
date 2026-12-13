# Internal readings of the free-set and cover proof

13 December 2026 · [Paper](../research/claims/C020.pdf) · [Claim and limits](../research/claims/C020.md) · [Checks](../results/22-private/README.md)

These are independent internal AI readings, recorded by the lead. No outside referee or formal certification of the whole paper is implied.

## Preliminary estimates and counterexample

The [first reader](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/104) challenged the two trace arguments from [the previous base](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/1c40712125b94a5c6f4afd852bb65106f5b47bab). The argument with two largest outside partners works, including the surplus from singleton values in the empty trace. With every coatom present, the full trace also gives d extra values. The private-class argument works if all private classes are singletons and exactly five pair values contain the central label.

The reader objected to the direct extension to a double class. The unused private label can be absent from four different triples. The lead reconstructed the suggested incident pattern as a [complete finite control](../experiments/22-private/check.py) with 130 values. It exhibits four triple coincidences and one quadruple coincidence. [The notes](../notes/22-private.md) preserve the failed step. Lemma 2.4 only selects the final label after seeing the output at the other representatives. It makes no claim that a double class pays for at most one triple.

## Independent challenge to the inequality

The [second reader](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/105) checked the inequalities against the issue proof and C017, and independently enumerated the integer constraints at a budget of 59. No profile survived. The closest case was ten labels with deficit one. The reader confirmed the two cover choices can be different, and asked for an explicit prior-rank justification, exact local restriction, and a clear statement of the formal limit.

The [paper](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/9c306dfa6c2ef02c8bfbfbed9e7be8d7f9fb54de/research/claims/C020.tex) gives the previous-rank argument directly for arbitrary assignments via C014. The projection from extraction is used only in Corollary 1.2. Lemma 3.1 restricts to one partner per selected value. The endpoint and local estimates come from C017, while Lemma 2.3 proves the new outside-partner bound. These steps address the objections without a hypothesis about a shortest model obstruction for arbitrary assignments.

## Formal reading

The [formal reader](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/107) checked the [first proof](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/6c3a6cb6179f4d8d975efea3b30c248744d83707) and the [comment repair](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/b282bd39ea07bdc81ee877f8091116aaa8e0055f). They reconstructed the negative trace tree, the positive restriction to the subtype deleting the omitted label, the filter partition, the arithmetic hypotheses and all nine axiom sets. They did not run a build. The lead ran the [clean replay](../results/22-private/lean.txt).

Two scope qualifications matter. The preceding-rank premise is universal over the indicated tables and covers, including unnormalized tables. Membership-based monotonicity makes the row independent of repetitions and order on short lists. The theorem counts positions even with duplicate outputs. Taking the list of distinct outputs is a separate set interpretation. See [the translation](../research/claims/C020.md). The arithmetic proves a uniform lower bound under the displayed hypotheses. The stronger individual rows in the paper and the incidence hypotheses themselves are outside that Lean theorem.

## Fresh paper reconstruction

The [fourth reader](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/108) worked from the [paper before edits](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/9c306dfa6c2ef02c8bfbfbed9e7be8d7f9fb54de/research/claims/C020.tex) and C014, C016 and C017. They did not use proof sources, issues or prior reviews. They reconstructed both free-set arguments, the coatom normalization, local cover, five incidence inequalities, the linear combination and all eight numerical rows. They found no fatal mathematical defect.

They requested four clarifications. [The revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/500309bfabe00042fb541f78214d2ba53dc99812) puts the definition of Scott domain before the corollary, spells out the finite rank-five reduction, defines supports and explains why the C017 estimates apply to sets independently of a model. It also states that no unchosen incident value can equal a nonempty restricted output, and gives the local coatom witness. The reader checked that diff against all four points. They found no remaining defect and noted that the endpoint argument is still compressed. Its full proof is in [C017, §5](../research/claims/C017.pdf). The numerical boundary is a limitation of the inequalities alone.
