# Two losses at every rank

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proof

## The result

Let H be an increasing map on all subsets of a finite set V of m≥2 labels. Suppose

    H(X) ⊆ X,       |X ∖ H(X)| ≤ 2.

Call a pair empty if H sends it to ∅. Write E for these pairs and U for the inputs containing at least one of them. Put T=2^(m−2).

**Theorem.** At least one of the following holds.

* The inputs in U alone give at least T distinct outputs.
* All inputs together give at least 2T distinct outputs.

In particular **|im H| ≥ 2^(m−2)**. Deleting a fixed pair attains the lower bound. No reset of small inputs, unique winner or idempotence assumption is needed.

In the [extensive formulation](../research/approaches/A038.md), take k=m−2≥1 and extend the assignment C by the full value V on sets of size at least k. Then H(X)=V ∖ C(V ∖ X) satisfies the hypotheses. Indeed the lost labels have empty image, and every triple has nonempty image. Thus there are at least 2^k−1 distinct proper values. This handles two extra labels at any rank, extending the [one-extra-label count](../research/claims/C016.md). A first failing uniform rank would require at least three extra labels. The [realization argument](../research/approaches/A040.md#model-scope) still requires the count at arbitrary excess to establish the proposed spectrum.

The simple count on U can fail even for two disjoint empty pairs. The [examples](2026-12-14-omission-closure.md#two-empty-pairs-still-need-not-give-the-full-count) give only 7 out of 8 and 15 out of 16 required outputs there. Their full images have sizes 16 and 32, attaining the second alternative.

## How the induction works

Write X+i for X ∪ {i}. The unrestricted conclusion at m follows from the dichotomy at m−1. To prove the dichotomy at m we may therefore already use the unrestricted conclusion through m. This order matters in the last case of the proof. At m=2 the unrestricted conclusion is immediate. The remaining arguments for the dichotomy work starting at m=2.

For m≥3 fix x. The restriction to inputs avoiding x gives at least T/2 outputs missing x. The positive projection

    K(Y)=H(Y+x) ∖ {x},      Y ⊆ V ∖ {x},

also satisfies the hypotheses. If it gives T outputs, these lift to T distinct outputs of H and the unrestricted conclusion follows. Otherwise its inputs containing an empty pair of K give at least T/2 outputs. On such a pair, H loses the two selected members of the pair, so x must survive. It survives on the larger inputs as well. Hence these outputs lift with x present and add to the count with x absent. This proves the unrestricted conclusion.

## A requirement on the counted inputs

Here is a subsidiary induction using the unrestricted conclusion. On b≥2 labels let F be any increasing contraction losing at most two, and G an upward family of inputs. Suppose there are labels a,b′, possibly equal, with

1. {a,b′} ∈ G.
2. For each i with F({i})=∅, at least one of {a,i}, {b′,i} belongs to G.
3. Every empty pair of F belongs to G.

Then **|F[G]| ≥ 2^(b−2)**. We call a and b′ the protected labels. We will use this lemma only in dimensions where the unrestricted conclusion is available, including smaller dimensions.

Induct on b, taking the full input if b=2. Suppose some unprotected label x survives on a pair with y. Delete x on one branch, fixing it absent in G. All three conditions persist. On the other branch use the positive projection K and require

    Y+x ∈ G     and     x ∈ F(Y+x).                               (1)

Every empty pair of K is empty for F. Both requirements hold on it by condition 3 and the two-loss bound. If x survives on its singleton the second requirement is automatic, and the same protected labels work since each empty singleton of K was empty for F.

Otherwise choose p among a,b′ with {p,x} ∈ G. Use p,y as the two new protected labels. Together they ensure (1). For an empty singleton {i} of K, if x survives on {i,x}, adjoining p suffices. Otherwise {i,x} is an empty pair of F, so adjoining y suffices. This establishes condition 2. Each branch now gives at least 2^(b−3) outputs, distinguished by x.

If there is no such x, every pair of unprotected labels is empty. Every input of size at least three either contains both protected labels or contains two unprotected labels. Hence it lies in G. If any pair is empty, reset all inputs of size at most two to ∅ and apply the unrestricted conclusion. All those outputs occur on G, including ∅ by condition 3.

In the remaining case there are no empty pairs and at most one unprotected label. Since b>2 there are exactly three labels a,b′,x with x unprotected. The pairs {a,x} and {b′,x} have just a and just b′ as outputs respectively. In particular F({x})=∅. By condition 2 one of these pairs belongs to G. The full input has a different output since both a,b′ survive. This finishes the subsidiary induction.

## Counting above empty pairs

On each nonempty-output pair choose one winner in its output. Say this label beats the other one. The winner must survive on every input containing the pair. A **common victim** of an empty pair is a third label beaten by both its members under these choices.

Suppose some empty pair has no common victim. We prove |H[U]|≥T by successively deleting labels. Call a label active if it wins some chosen match. We can delete any active x that belongs to an empty pair provided a pair without a common victim remains after deletion. For inputs avoiding x, keep the choices on the remaining labels and repeat. The empty pairs of the restriction are exactly those avoiding x, and its eligible inputs still belong to U.

For the positive projection require

    Y+x ∈ U     and     x ∈ H(Y+x).                                (2)

Protect a label p with {x,p} empty and a label y that x beats. Together they ensure (2). For an empty singleton of the projection, if x survives on its extension by x, adjoining p suffices. Otherwise the extension is itself an empty pair and adjoining y suffices. Each empty pair of the projection satisfies both requirements. Thus the subsidiary induction gives at least half the current target on this branch, all with x present in the original output. The negative branch supplies the other half. The deletion rule requires at least three labels, so both branch counts use dimensions of at least two.

At termination let B be the inactive labels belonging to some empty pair. If |B|≤1, take an empty pair without a common victim containing the sole member of B if there is one. Every empty pair meeting B has this property. Any other label incident to an empty pair could have been deleted while keeping the chosen pair. Thus there is just one empty pair. Every outsider beats at least one member, so all inputs containing the pair are recovered by their outside trace. This gives the target.

If |B|≥2 every pair in B is empty, since neither member wins any match. No active label can belong to an empty pair since it could then have been deleted while preserving a pair in B. Thus E at this stage consists of exactly the pairs in B. Every outside label beats every member of B.

Fix any outside selection Z and project the output of X ∪ Z onto B for X ⊆ B. Require |X|≥2. This upward family satisfies the three conditions of the subsidiary induction, with **any two distinct** protected labels in B. In particular each singleton can be extended to a pair using one of them. Hence at least 2^(|B|−2) different projected values occur. This uses the unrestricted conclusion through the current dimension, including when B is the entire ground set.

All the counted inputs contain an original empty pair and reveal the exact outside trace Z. Summing over Z and reversing the deletions proves the first alternative.

## When every empty pair has a common victim

We prove the second alternative. Call X good for the chosen matches when every outsider beats a member of X. At least one side of each complementary pair is good. Otherwise take an outsider witnessing each failure. Their pair must be empty, and its common victim would lie on one of the two sides, contradicting the corresponding failure.

Suppose distinct good X,Y have the same image C. Each member of X ∖ Y beats some member of Y by goodness. That member lies outside X, since otherwise the winner would belong to C ⊆ Y. The reverse statement holds as well. Thus both differences are nonempty, and neither can be a singleton since then every vertex of the opposite difference would beat its only vertex, leaving that vertex no possible win in return.

The two-loss bound forces X=C ∪ P and Y=C ∪ Q with P,Q disjoint pairs outside C. Both pairs are empty by monotonicity. All four cross matches between P and Q exist and alternate, since each of the four vertices needs a win across. A common victim of Q cannot belong to P by alternation or to C because Q was lost on Y. It therefore belongs to Xᶜ. Thus H(Xᶜ) contains Q.

**Every input W with H(W)=H(Xᶜ) is contained in Xᶜ.** It must contain Q. If it contained a member of P, that member would survive by beating one in Q. For each c∈C the triple Q+c has image {c}, since its image is nonempty and contained in H(Y)=C. Thus c too would survive if present in W. Neither possibility is consistent with the output lying in Xᶜ.

In particular no proper subset W of Xᶜ with this same output can be good. Any vertex in Xᶜ ∖ W would beat a member of W and hence survive on Xᶜ, an impossibility. This step does not require Xᶜ itself to be good.

From each complementary pair choose a good side X. Keep it if its output is unique among good inputs. Otherwise use Xᶜ instead. Distinct kept inputs have distinct outputs. A replacement cannot collide with a kept input from another pair by the preceding paragraph. Two replacements with the same output would each be contained in the other by the displayed property, so they too would come from the same pair. This gives the claimed count.

## Scope and next test

This completes the induction. The proof recovers the [loss-one bound](../research/claims/C016.md) when every pair has a winner, since the common-victim premise is then vacuous. At loss two the conclusion concerns the actual image. The proof does not claim that the choice of rows on different inputs may ignore monotonicity. For example the collision repair uses the response on a triple to force a survivor on all inputs containing that triple.

The main question still requires arbitrary d. Replace pairs by d-sets and T by 2^(m−d). Is the same dichotomy true? The unrestricted conclusion would again follow from the alternative one dimension down. It remains to establish the alternative itself.

## Independent finite controls

Run `python3 -B results/omission_rank_two.py` with Python 3.11 or later and assertions enabled. [Code](../results/omission_rank_two.py) · [Output](../results/omission_rank_two.txt). There is no seed, solver or timeout. The checks use [the generator of all increasing contractions](../results/chain_control.py) and actual image sets. There are 9, 215 and 144,464 maps of loss at most two on two, three and four labels respectively. The program checks both alternatives and selects the lowest surviving bit to test the common-victim split. It enumerates all upward families and checks the protected-label bound on the minimal applicable ones, sufficing by inclusion for all 6,438,105 applicable map and family pairs.

A six-label control takes the labels to be bits 1,2,4,8,16,32 and the masks of those they beat to be 36,40,34,33,15,16 respectively. Return every selected label beating another selected label. The empty pairs have masks 3 and 12. Choosing a good side without the last bit when possible, the selected inputs 19 and 28 need replacement. Substituting their complements gives 32 distinct outputs out of 42 in total. Thus simply asserting that all good inputs have different outputs would fail.

The proof grew from the disjoint-pair examples, first treating matchings of empty pairs, then graphs with no triangle. In the presence of triangles a replacement need not be good. The proof instead shows that its input contains every other preimage of its output. The separate induction originally tracked two increasing requirements each witnessed by a singleton. The three conditions above isolate exactly the extension properties used in that proof.

## Formal proof and audit

[Definitions and counts](../standalone/OmissionTwoBase.lean) · [Anchors](../standalone/OmissionTwoGuard.lean) · [Deletion](../standalone/OmissionTwoPairs.lean) · [Repair](../standalone/OmissionTwoGood.lean) · [Induction](../standalone/OmissionTwo.lean) · [Assignments and models](../standalone/OmissionTwoModels.lean).

In `Independent.OmissionTwo`, a list v with no duplicates names the ground set. `Valid` requires an increasing contraction on predicates. After the loss of two distinct selected labels from v, every further selected label from v must survive. A map given only on the ground set extends by ignoring other labels. `Many` counts any list covering the outputs on the specified inputs in v, even with repetitions or extra entries. Listing each distinct value once recovers the image inequality.

For length k+2, `dichotomy` proves the two alternatives, and `bound` gives the unrestricted count. The proof uses smaller lists on the same type. Resetting outputs outside the required family to the empty set is used only when the discarded inputs cannot lose more than two labels. At the assignment interface `assignment` takes k≥2 and k≤m≤k+2, complements a short-input assignment using the [single-winner module](../standalone/OmissionWinners.lean) and pads to k+2 labels with labels that never survive. It proves 2^k≤n+1 for n covering proper values. The extra value covers the empty output after complementation.

By `large`, a [family minimum](../standalone/FamilyResult.lean) outside the proposed spectrum requires at least three labels outside a shortest nonface. By `obstruction` this applies to a family extracted from **any** actual first failure outside the spectrum under the model hypotheses of [A040](../research/approaches/A040.md#model-scope), in any carrier universe. There is no general upper bound of two on this difference.

Two independent source reviews passed on base `c6e8ee12efc361e8442f94ce8657073ed5e6b47c` with the six Lean sources above (Git blobs in link order `8261ce05`, `9ce9612f`, `3fd3f97d`, `24cc430b`, `819cfcf2`, `10a1a5b9`). Clean `python3 standalone/check.py` on Lean 4.36.0 passed all 1,248 exact checks and both kernels, 7,116 declarations. Export SHA256 `bef76666b0899b929127801d80dc039c28ad04a718b23c9bad40d6de89b4e2f7`. The 1,148 previous policies are unchanged. Of 100 new roots, 42 use no axioms, 11 use choice alone, two use propositional extensionality alone, six use propositional extensionality with quotient soundness and 39 use all three.
