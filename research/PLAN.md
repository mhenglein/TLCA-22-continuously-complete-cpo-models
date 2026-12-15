# Verification plan

13 December 2026 · Codex TLCA-22 · base 9375007 · A001 / C001

The [original question](problem.md) specifies the quantifiers. Check prior work before pursuing [fixed point selection](approaches/A002.md) or [limits](approaches/A003.md). Peng's result makes both original routes unnecessary if it transfers.

1. Read Theorem 1.3 and Proposition 5.3. Try to falsify the transfer with an unpointed carrier or nonunique representatives. Look for hidden compactness or countability assumptions.
2. Check that U and U I are closed and outside both congruences. Prove equality for every environment of every full model. Specialize separately, without assuming η for the β case.
3. Test the types on a singleton model and a free variable. Compare the source and formal statements independently. Replay only the Scott proof and local consequences from pinned sources, with exact axiom checks.
4. A failure to build leaves verification pending. A missing semantic case reopens only that case. A verified uniform witness closes both questions. No search or novelty claim is needed.

## Follow-up on proof robustness

[Direct comparison plan](approaches/A004.md) and [proof](claims/C002.md). Compare the original and alternative proofs with the same definitions. Fail if the direct proof imports the old maximum, check both in the same export and preserve the original result's attribution.

## Standalone check

[A005](approaches/A005.md) gives the route, failure criteria and independence boundary.

The [initial independent replay](../results/standalone.md) checked 24 declarations. The [context check](../results/context.md) covers 40, the [first example](../results/cliques.md) covers 63 and the [extensional example](../results/eta.md) covers 105.

## Strengthen, simplify and separate the assumptions

1. [A006](approaches/A006.md) replaces the pair of normal suffixes by arbitrary suffixes in every finite context. Check both implications, arbitrary assignments and the empty context. Recover both exclusions without assuming η soundness.
2. [A007](approaches/A007.md) uses compact descent for the least upper bound, including the empty family. Check that the remaining infimum uses only a sequence and revisit the hypotheses for bottom.
3. [A008](approaches/A008.md) compiles the restricted result before introducing full representation. Test two limit laws and the meet shortcut. For the original class derive every required property without assuming the meet. Treat strict separation of classes as a separate question.
4. [Paper](claims/TLCA22.pdf), [review](../reviews/context.md) and [audit](../results/context.md) cover C003 to C006. Replay the Lean source from a clean checkout and check the integrated source by tree hash.

## Test the weaker hypotheses on a nontrivial model

[A009](approaches/A009.md) separates coherence of a point from a relation preserved by application. Check the exact criterion on all self-maps, then verify arbitrary environments and apply C006. Test an order automorphism and determine the smallest possible range of a missing map in this model. [C007](claims/C007.md) answers both tests. The [review](../reviews/cliques.md) checks the interpretation and the proof separately.

## Require extensionality on the entire carrier

[A010](approaches/A010.md) gives an inverse on all saturated points. [A011](approaches/A011.md) makes the construction symmetric under an exchange of two relations. Recheck C006, uniqueness, βη soundness and the minimum range. Test representability against an order and application automorphism, including every closed denotation. [C008](claims/C008.md) proves the separation and the comparison with a represented map having the same range. See the [independent readings](../reviews/eta.md) and [fresh replay](../results/eta.md).

## Remove all nonidentity application automorphisms

[A012](approaches/A012.md) changes one label relation. Test the output pairs available from each input pair. Recover order using binary cuts and arbitrary points by induction on individual tokens. Replace the old symmetry argument on closed inputs with one-way transport. [C009](claims/C009.md) proves the rigid example and the contrasting obstruction for the bare order. See [reviews](../reviews/rigid.md) and [verification](../results/rigid.md).

## Publication requirement

For every current and future paper, publish real editable LaTeX, all local build dependencies and its matching compiled PDF in this public repository. Link the source and PDF directly in the README. Follow the [academic article standard](../AGENTS.md) and [edition plan](approaches/A020.md), credit prior authors, distinguish hypotheses from proved results and state the exact Lean coverage. Label unfinished work and its remaining gap. Verify a clean bounded build, inspect every page, review changes and check links and file contents on public main. The task stays open until the GitHub readback succeeds. No submissions outside the project.

[A015](approaches/A015.md) covers the five papers current at step 1. Step 2 and later papers inherit this requirement. [A017](approaches/A017.md) makes LaTeX the single paper source. Publish the PDF as the reading copy. Retain short claim records at existing Markdown paths with the evidence, review and Lean links. Never regenerate a paper from those summaries.

## Finite ranges after C009

Use this order. The investigations build on the example and do not change Honsell's question. Keep the later targets provisional until independently checked.

1. [A013](approaches/A013.md). [C010](claims/C010.md) proves the implication through six and surjective rigidity. Directed completeness and extensionality can be dropped for the implication.
2. [A014](approaches/A014.md). [C011](claims/C011.md) proves the 2^n − 1 bound for n-coherent Scott domains and a missing map using two copies of a truncated cube. Its proof does not show minimality of the missing range.
3. [A016](approaches/A016.md). [C012](claims/C012.pdf) attains seven on a rigid extensional 3-coherent model, retaining bounded ranges and agreement on closed inputs.
4. [A018](approaches/A018.md). [C013](claims/C013.pdf) attains the sharp threshold at every n ≥ 2. The examples also have exact coherence, the closed-input comparison and surjective rigidity.
5. [A019](approaches/A019.md). Classify the possible first finite failures. [C014](claims/C014.pdf) gave the two gaps through 30. [C015](claims/C015.pdf) proved that proper application embeddings exist even in the rigid examples. Keep strong and strict embeddings separate. [A021](approaches/A021.md) and [C016](claims/C016.pdf) solve the one-extra-label case. [A022](approaches/A022.md) and [A023](approaches/A023.md) reached 53 and 56 in Lean. [C017](claims/C017.pdf) also preserves the alternative projection proof. [A025](approaches/A025.md), [A026](approaches/A026.md) and [A028](approaches/A028.md) reached 58, 59 and 60 on paper. [A029](approaches/A029.md) and [C022](claims/C022.md) close rank six and reach 101 on paper. [A030](approaches/A030.md) and [C023](claims/C023.md) reach 107 using two weighted counts. [A034](approaches/A034.md) and [C026](claims/C026.md) reach 108 using the omitted pair. [A035](approaches/A035.md) and [C027](claims/C027.md) reach 109 using a common omission. [A036](approaches/A036.md) and [C028](claims/C028.md) reach 110 by tracking exceptions. The complete Lean implication still reaches 56.

The main objective is the uniform inequality at arbitrary rank. [A024](approaches/A024.md) and [C018](claims/C018.md) prove extraction and realization in Lean. Theorem 4.2 on paper gives the equivalence. At a first failing rank, combine the free-set restriction and [label bound](approaches/A027.md) with the complementary inputs in [C021](claims/C021.md) and the tournament and cumulative counts in [C022](claims/C022.md). Test the remaining interval 111–126 at rank seven. For more than k incident values the missing-colour map may vanish on pairs. Test whether the [matching inequalities](approaches/A030.md#upper-families-and-matching) hold beyond the case of winners in blocks. At seven, control repeated values across several labels. A countermodel needs the first failing rank and the corresponding minimum.

[A031](approaches/A031.md) and [C024](claims/C024.md) rule out using one upward family of distinct outputs for the general matching step. Even a subexponential loss in selector size fails on products. For matching itself a subexponential factor would suffice. Test the minimum required capacity when upper slices overlap. Keep the numerical inequality separate from these two stronger tests.

[A032](approaches/A032.md) and [C025](claims/C025.md) exclude packing disjoint intervals as a universal proof. Next test fractional covers on systems with a single chosen survivor for each minimally required input. A universal fractional lower bound would imply the count. In parallel, test the separate matching bound using the actual outputs. Do not transfer a failure of either strategy to [C018](claims/C018.md) without a failing assignment and minimization.

[A033](approaches/A033.md) gives an equivalent fixed-rank test for integral covers using rows of missing colours. Use the simultaneous list restrictions at rank four. A failure there would settle only this stronger question. For the main objective keep the separate matching and actual-output arguments open.

[A034](approaches/A034.md) uses the pair omitted by a value and the [new article](claims/C026.tex) records the result alongside [its PDF](claims/C026.pdf). Check the effect of common omissions when k−1 incident values cover all labels. For larger covers compare the simultaneous local costs at two labels with a shared pair value. Preserve the full publication checks in [AGENTS.md](../AGENTS.md) for each new edition.

[A035](approaches/A035.md) and [C027](claims/C027.pdf) establish the common omission. When a minimum cover has k−1 values and there is no extra, the exchange gives two independent omissions for k ≥ 6 in the absence of a free (k−1)-set. The [two rules](approaches/A035.md#after-exchanging-two-labels) show why the mixed inputs must also be on the list. Next test the case of several omitted labels in a free projection. Use the positions in the whole projection, since the selected rows may miss some of them. Keep the original goal of 2^k − 1 at every rank.

[A036](approaches/A036.md) and [C028](claims/C028.pdf) bound the unlisted values caused by a failed omission. At a first failing rank the general estimate uses only smaller ranks. Next control overlaps between these families. For each possible shared output compare the union of the pair values it must contain with the size cap on its smallest input. Keep the [paper proof](claims/C028.tex) separate from the [formal steps](../standalone/OneExtra.lean).

[A037](approaches/A037.md) and [C029](claims/C029.pdf) give the sharp joint estimate for overlaps with a common part and realize the bounds with actual partners. [Theorem 4.2](claims/C029.pdf#page=5) gives a restricted problem equivalent to the uniform one. The construction needs a higher rank. It has too many values avoiding the central label to be a failing assignment. Next test whether all projections at a first failure can satisfy the upper bound on avoiding values in [Remark 4.4](claims/C029.pdf#page=7). The aim is still 2^k − 1 at every rank. Keep the [Lean image comparison](../standalone/CommonCore.lean#L234) separate from the paper argument. Maintain editable LaTeX, matched PDFs, the source archive and the checks in [AGENTS.md](../AGENTS.md).

[A038](approaches/A038.md) rules out a relative half bound and uniform averaging across arbitrarily many labels. [C030, Theorem 1.2](claims/C030.pdf#page=2) reduces the whole spectrum to a bound on just one label with an arbitrarily slowly growing excess d. Next try to show that the image has 2^(k−o(d)) distinct values on this class. Compare omission probabilities at different input densities and check products of the one-erasure examples. [Lean](../standalone/BoundaryLift.lean) verifies the local construction under its stated hypotheses. Maintain the existing LaTeX source, PDF, ZIP, independent readings and public verification requirements.

[A039](approaches/A039.md) and [C031](claims/C031.pdf) give a linear bound for the entropy lost under monotone deletion and a sharp limit for a list of input distributions on ordered blocks. [Lean](../standalone/EntropyLoss.lean#L169) checks the conditional finite inequality behind the simpler bound. Next test whether individual biases chosen for each map can give m−d bits, or identify a map that excludes all product laws. Keep any obstruction to this method distinct from a failure of [the exact count](claims/C018.md). Retain the publication standard, independent review and clean replay for proof changes.

## Bounded rank-seven attempt, 15 December 2026

The [draft](../notes/2026-12-15-a040-focus125-limits.md) on [issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) stops at budget 125 with two remaining cases. For an active list test equality of the sets of unlisted retained values forced by tight omissions. For inactive centres compare the required extra shared occurrences with the same physical supports used in deletion. Leave 126 for after 125. The [published paper](claims/A040.tex), [C017 assumptions](claims/C017.md) and [original question](problem.md) retain their separate scopes.
