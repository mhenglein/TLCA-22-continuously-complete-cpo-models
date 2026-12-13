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

The [self-contained proof](claims/C004.md) and [syntax appendix](claims/C003.md) now have a separate [one-command check](../results/standalone.md). It uses the bundled standard library, 24 exact axiom checks and a second kernel.
