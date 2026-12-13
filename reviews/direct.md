# Review of the direct proof

13 December 2026 · [#5](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/5) · C002 · Two read-only AI reviewers and integrator. No human review claimed.

The mathematical reviewer received the proposed finite tests and a proposed second cut. They reconstructed the argument with a projected input and a core threshold. They found no counterexample. They pointed out that the second cut cannot **produce** a separator. Correct. We first produce k with the entire directed family of finite tests. Only then do we apply the cut to show relative primality. In that dichotomy the relevant alternative is **k ≤ s**, not s ≤ k. The implementation uses an arbitrary ambient threshold q and outputs x q on success, which ensures the two outputs are ordered.

The second reviewer checked the implementation in the worktree based on c86104f, including untracked Lean sources. They confirmed the sequence from `survivor` through `maximum` and `equation`, the separate `directFull` transfer and the excluded imports. They saw no circularity. The finite-image step flagged as outstanding by the first reviewer is in `Direct.finite`. Compactness alone suffices downstream. The extra primality conclusion is a corollary.

The second reviewer requested a readable account of selection, the finite lower set and the minimal pair, and fresh replay before accepting the direct argument. See the [proof](../research/claims/C002.md). We keep both routes in the audit. The optional `ofMeet` shortcut is separate. It explains the simpler special case without smuggling a meet assumption into the general proof.

This is a local alternative to part of Peng's proof. No claim to a wholly independent solution, priority, shorter proof of every supporting theorem or a new class of models.

**Outcome.** Accepted for this scope after the [fresh replay](../results/direct.md). No outstanding mathematical objection.
