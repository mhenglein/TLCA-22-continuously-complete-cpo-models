# Independent reading of A040 on guards and interval covers

15 December 2026 · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Draft `aa3e98a0a3e48530d9c34c1ad7ad9f022df62454` · Compared with main `b422ae9dc015546d5003d884e87187e7837ed493`. The two trees agree under `standalone/` and `formal/`.

**Reading outcome.** I found no false implication in [varying blocks](../notes/2026-12-14-omission-vary.md) or the [cover transfer](../notes/2026-12-14-omission-transfer.md). Separate AI-assisted adversarial readers reconstructed the two arguments. This review is ordinary mathematics with finite checks. It does not certify the other pending A040 arguments. No new kernel result or claim of external peer review.

## Which choices must be made first?

Take nonempty finite alphabets of physical labels. Fix one function per position returning a reply in its own alphabet independent of its own letter. Given a partial input, its active letters occur in its actual answer by extensivity. At each inactive position, *all* possible replies over completions are omitted. Indeed extend the active input by the other positions except the one under test and use inclusion. This also forces the same yes and no tests throughout the complementary interval, after reversing the membership bits. Repetition of a physical label causes no difficulty.

In the draft the guard word exists before any first-block test. A deleted arrow j→i means that for every setting outside i, some setting of i makes the **reply at j** equal the preassigned letter at j. The witness setting can depend on j and the outside inputs. A local leaf is chosen with the later letters set provisionally. Freeze every later source affecting some inactive first-block position, including sources needed for different possible replies at that position. Then take a present or absent bit at each frozen source and complete the remaining tree. Three different restorations justify the omissions.

* For an inactive first-block position restore its local completion and every frozen letter. No unfrozen later input affects that reply.
* For an absent frozen source vary a corresponding inactive first-block input. All other positions can keep the specified letters.
* For an inactive residual position restore precisely the parameters used to obtain its subtree. Restrictions preserve independence of one's own input and the guard condition on surviving endpoints.

Each restoration fixes the **same active input**. It is unnecessary for the restorations to be simultaneous. This order also proves the weighted version. A globally passing list passes the local test, dictates a unique frozen bit pattern and incurs residual load at most one for each passing local test. Summing after multiplication by the local weights proves the bound, even when the same physical set is obtained several ways. The root omission conclusion uses an actual tree or a separate lower bound on weight forcing that label.

At a fixed restriction, with at most one feedback position, first set that input temporarily and solve the other equations in order. Ask about the resulting reply there. In the absent branch keep the temporary input, in the present branch set the input to the reply and solve the remaining equations again. This proves the internal claim, including the acyclic case and restrictions deleting the feedback position.

For a direct example take disjoint binary alphabets and replies `(j xor h, i, 1−i)` on input (i,j,h). With both later provisional letters zero, all three questions can have answer absent. The last two replies cannot both be zero on the same completion. This obstruction to a joint completion needs at least three positions since two absent positions depend only on one another and the two witness letters can be combined. The [conditional guard lemma](../notes/2026-12-15-a040-guards.md) weakens the graph hypothesis.

## What a failure of the cover bound would transfer

Write τ* for the minimum mass meeting each interval [H(X),X] in at least one unit, H increasing and contractive on m=k+d labels with loss at most d. The forward direction caps weights at one, discards two binomial tails and averages. The exponential rate of the tails per m is log₂(4/3)+log₂(3)/4<1, and k/m tends to one. The total-mass version needs one unbounded sequence of ranks and a **uniform** exponent error o(d) there, for all qualifying tables and covers.

For the reverse direction let W<2^a₀ be a fractional failure on m₀=a₀+b₀ labels. Take h copies. With ⌈(hm₀ ln 2+1)W^h⌉ independent samples from normalized product mass the expected number of unhit boxes is at most exp(−1). For large h this uses fewer than 2^(ha₀) points. Zero loss would force the identity and rank zero requires at least one point, so both new parameters a,b are positive. Sampling is only needed for the integral assertion.

Use the draft's r=512⌊d/130560⌋ and l=⌊r/max(a,b)⌋. Its product and padding bound W₀ satisfies log₂ W₀ ≤ r−l log₂(2^a/N), with l/d tending to a positive constant. A good core set G of size r+⌊√d⌋ would put disjoint intervals at G∪S for every subset S of the other labels. On those labels the whole interval has trace S by monotonicity and contraction. Their number exceeds W₀ eventually. Smaller good sets extend to that size. This argument uses cover mass alone.

I checked the imported [winner construction](../notes/2026-12-14-omission-winners.md) at the places the transfer needs it.

* The three regions fit since d=o(k). For separated A witnesses the logarithms of the two counting factors are at most 20t and 22·34t for large d, jointly below d/128. Excluding previous witnesses costs at most 2^(d/128)(24/255)^⌈d/8⌉<1. The B encoding and disjoint witnesses operate on disjoint types of winning sets. For a fixed label its blocks are disjoint by construction, while collision tests between distinct labels use independent permutations. At d=⌈log₂ k⌉ even ⌊(m−1)/d⌋ is o(2^d).
* The dense and boundary tests use a surviving B region and the two distinct new extensions of U∪T respectively. For a putative good set of size d+⌊√d⌋, all exceptional wins outside it use at most one witness since 2(d−t)−d/4 exceeds this size. If any exceptional old win occurs, the set contains at most d/4+⌊√d⌋+t old labels and that one witness can supply at most t more. This cannot account for d−r dummies. Without such wins all dummies are present and a good core set follows. This is the only use of the good-core exclusion here.
* For the moment on F₀ the exceptional tail after multiplication by 2^(d+r) still vanishes since √(d/m)|F₀|/d tends to infinity. Off the tail, the per-label probability bound is o(1), using q≤m below d⁶ and q=o(2^d) above it. Orderings are independent across old labels at fixed input. The A moment allows all old labels for two or more contributing witnesses and at most t for one. After picking the witnesses, independence of the **input bits** on F₀ and A gives the product bound for 2^|E(Y)|.

Here is a slightly cheaper lift. For every new trace Y, core point Z of mass w(Z) and P⊆E(Y)∖Z, add w(Z) at Z∪Y∪P. **Sum** masses arriving at the same point. For any input X with new trace Y and any Z in its core interval, use P=(E(Y)∩X)∖Z. The point is inside X. It contains all new winners, all old winners from rules 1 and 2 and all old winners from rules 4 and 5 by monotonicity on the core. Rule 3 adds no old winner. This needs no lower inclusion on sparse B inputs. Summing over the admissible Z gives at least one. Cost before capping is

    Σ_Y Σ_Z w(Z) 2^|E(Y)∖Z| ≤ W₀ · 2^(k−r+o(d)).

Taking only the largest incoming weight can fail. On {a,b} let the only nonempty output be {a} at the full input. Give ∅ weight 1 and {a}, {a,b} weight 1/2 each. With E={b} and full old input, the only possible lifted point on the old labels is {a,b}. Its two half units must be added. This example concerns the rule for lifting a given cover.

## The dual and the model conclusion

With one winner per (d+1)-set, the intervals of size-|X|≤d inputs are all met by ∅, forced by X=∅. No other interval contains ∅. Consequently the optimal packing on the short inputs alone has mass **τ*−1**, by finite linear programming duality. This unit has no asymptotic effect. With every alphabet V, any eligible winning set avoiding S has complement of size k−1 containing S. Fill the remaining other positions with that complement. Repeated letters cannot create additional winners. This proves the stated completion formula.

Unit mass on each distinct H output is feasible. Thus the universal cover bound implies the universal image bound. A small cover alone supplies no consistent increasing choice across the intervals. Even a small image table supplies only an upper bound on its family minimum. [C018](../research/claims/C018.md) and the [formal reduction](../standalone/OmissionRank.lean) use a least failing rank and the finite minimum, under the model hypotheses in [A040](../research/approaches/A040.md#model-scope). The two draft proofs leave 111–126 unresolved.

## Checks

Run with assertions enabled from the repository root using Python 3.12.4. The [new control](../results/a040_overnight_audit.py) uses exhaustive finite loops and exact rational arithmetic. The [transcript](../results/a040_overnight_audit.txt) covers the two guard examples, 97 core map and half-integral cover pairs and all 64 four-label tournaments. It is independent of the earlier checkers. The original three transcripts also matched. No formal build was run for these ordinary arguments.

```sh
python3 -B results/a040_overnight_audit.py | diff -u results/a040_overnight_audit.txt -
for name in vary transfer winners
do
    python3 -B "results/omission_rank_$name.py" | diff -u "results/omission_rank_$name.txt" -
done
python3 -B scripts/research.py check
git diff --check
```
