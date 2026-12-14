# Asking questions in a fixed order

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proof

## A test at every rank

Let H be an increasing contraction on subsets X of m labels V. Fix a total order of the labels. At X, call x essential for p if p∈H(X) but p∉H(X−x). Assume

    For each X and p∈H(X), at most one x∈H(X) later than p
    is essential for p.                                               (1)

This is a condition on **other survivors** in the same input. One sufficient description uses rules, each with a nonempty trigger T and a specified winner p∈T. Return the union of the winners whose triggers lie in the input. Require at most one member of each trigger later than its winner. Indeed if p survives, any one rule causing this must contain every essential label for p. The rule test includes arbitrary directed graphs by using triggers of size at most two. Earlier companions may occur in any number, with no bound on trigger size.

**Theorem.** Under (1), for any d≤m bounding the loss |X∖H(X)|, there is a [forced tree](2026-12-14-omission-tree.md#the-theorem) of depth k=m−d. All its questions follow the given order, skipping labels as necessary on individual branches. At positive rank the first survivor on V in that order works as first question.

As a consequence let a family of rows contain ∅ and meet [H(X),X] for every |X|>d. There are at least 2^k distinct rows. At positive rank some label occurs in at least 2^(k−1) rows and is absent in at least as many. This works after resetting all small inputs. Indeed truncate the tree at depth k. On any path answering yes at least once there are at most k−1 no labels. Use the input omitting exactly the no labels. By monotonicity the lower endpoint contains all yes labels. Use ∅ for the remaining path. Any two paths force different rows and either side of the first question has 2^(k−1) leaves. Thus in the [assignment formulation](../research/approaches/A040.md#target-and-route) the first label has at least 2^(k−1) distinct omissions whenever complements of assignment values give these rows after adjoining ∅.

### The algorithm and proof

Start with X=V, P=∅. Keep P⊆H(X), where P consists of the yes labels and X omits exactly the no labels. Scan the given order once. At x ask exactly when

    x∈H(X)    and    P⊆H(X−x).

On a yes add x to P. On a no remove x from X. Otherwise skip x. Each answer preserves feasibility. At the end of the scan let R=X∖P be the unasked labels. A skipped x still surviving at the end must, by monotonicity, have survived when considered. Thus some earlier yes p would have stopped surviving on its removal. The same p still fails on X−x and is present in H(X). Assign x to such a p. By (1) the assigned p's are distinct.

Form D from all labels in X∖H(X) and all these assigned p's. Then D⊆X, |D|=|R| and H(D)=∅. Indeed the lost labels cannot survive on D by monotonicity. For an assigned p the corresponding x lies outside D and p fails on X−x. Thus |R|≤d, since any empty-output set loses its entire size. Each path has at least m−d questions, proving the theorem.

This proof gives an input-dependent conclusion useful for composition. Write

    ρ(X) = max { |D| : D⊆X, H(D)=∅ }.

A variable-depth tree with forced answers can stop on a path with witness X whenever its number of unasked labels is at most ρ(X). The scan above achieves this at every leaf. We call this the leaf condition. It implies the depth bound by truncation. Any leaf witness may be enlarged to the complement of the no labels, since ρ and H are increasing.

### Several skipped survivors can share an earlier answer

There is a more general criterion. Write E_X(p) for the set of all labels essential for the survivor p, including p itself. Put

    B_X(p) = {p} ∪ {x∈H(X) : x is later than p and x∈E_X(p)}.

It suffices that

    for every X and p∈H(X),  ⋂_{x∈B_X(p)} E_X(x) ≠ ∅.                 (2)

For a singleton B_X(p) take p. For B_X(p)={p,x} take x. Thus (1) implies (2).

At the final X the sets B_X(p) over the yes labels p cover H(X), by the same skip argument. For each p choose a label in the intersection in (2). Delete all the chosen labels from X. The output becomes empty by monotonicity, since each survivor loses a label essential to it. We delete at most |P| labels even if the choices coincide. This leaves at least |R| labels and proves the leaf condition.

For example, take the inclusion-minimal nonempty-output inputs to be proper consecutive arcs in a cyclic order, with the first member of each arc surviving. Keep only that winner on each such arc and take their unions on larger inputs. This preserves all empty sets. Each surviving label has one minimal trigger since two arcs starting at it would be nested. Its essential labels at any input where it survives are exactly that arc. Every other arc starting in this one contains its last member, since otherwise it would be a proper subarc, contrary to minimality. That last member works in (2) in **every** scan order.

With all arcs of length r, 3≤r<m, and just these winners, (1) fails for every order at its first label on V. The rank is ⌈m/r⌉, the minimum number of deletions hitting all arcs. Indeed each gap between successive deletions must be at most r and taking every r-th label from the first suffices. The loss m−⌈m/r⌉ exceeds two for m≥5. There is no decomposition of this map into two or more ordered blocks as below, since each vertex needs its immediate cyclic successor.

### A separate test using actual outputs

Let k=m−d with d the largest size of an empty input. Choose a smallest set D meeting every inclusion-minimal nonempty-output input. Its size is k by complementation. For each i in D some such input T_i meets D just at i by minimality. Suppose these T_i admit choices p_i∈H(T_i) such that **every input retaining p_i contains i**. This is automatic if each label has at most one inclusion-minimal input on which it survives. In that case T_i is this input for any of its survivors.

All p_i are distinct since p_i cannot survive on T_j for j≠i. On inputs (V∖D)∪Z with Z⊆D exactly the p_i indexed by Z survive among these k labels. Each chosen i has T_i present, and any unchosen i is absent. Thus all 2^k patterns occur. Each p_i meets the absolute omission target, even after resetting small inputs, since only the empty pattern uses at most d labels. This proof uses actual outputs. Enlarging them inside the intervals could lose the implication from p_i to i.

## Two losses suffice for the leaf condition

Here we do not need (1). Suppose H loses at most two labels per input. We give a tree obeying the leaf condition, by induction on m.

If some x belonging to an empty pair {x,p} survives on a pair {x,y}, ask x first. On the negative branch use induction with x removed. On the positive branch use the [protected-label tree](2026-12-14-omission-tree.md#two-smaller-tree-lemmas) for K(S)=H(S+x)∖{x}. Require that x survive and that S+x contain an empty pair of H. Protect p,y. Indeed these two labels ensure both requirements. For any K-empty singleton i, either x survives together with i and adding p suffices, or {x,i} is itself empty for H and adding y suffices. Every K-empty pair already meets both requirements since both losses are used. This gives m−3 further questions at witnesses with ρ≥2, as needed. This branch requires m≥3, automatic from p≠y.

If no pair is empty, we may use only one winning rule per pair on the labels with empty singleton, and singleton rules for all other labels. The resulting map is contained in H, has exactly the same empty sets, and satisfies (1) in every order. Its tree therefore works. This covers also m≤1.

Otherwise let B be all the endpoints of empty pairs. No member of B wins on any pair by the first case. Thus all pairs within B are empty, and each outside label survives on its pair with every member of B. Ask all outside labels. For any selected outside part Z project X↦H(X∪Z)∩B to B. Use the unrestricted [two-loss tree](2026-12-14-omission-tree.md#the-theorem) there, enlarging each witness to include at least two labels of B. Then ρ≥2 for the original input and each selected outside label survives. This proves the induction.

## Ordered blocks

Assume V is partitioned into ordered blocks. Suppose that the output on any block depends only on inputs in that block and earlier blocks. For each block, after fixing **any** earlier input with empty output, consider the residual map on this block. Assume that each such map either loses at most two labels or satisfies (2) in some order. These alternatives and orders may vary with the fixed input.

Then the leaf condition holds globally. In particular the sharp count and one-label theorem above apply at every rank, using the actual global loss bound d. We do not sum the separate maximum losses.

Indeed first use the local tree on the first block A. On one leaf let Z be its input. There is an empty subset P of Z with size at least the number of unasked labels in A. For the remaining blocks B use induction on

    K(Y) = H(P∪Y)∩B.

The conditions still hold. An empty prefix in K gives an empty prefix together with P in H since later labels cannot affect A. For each leaf with witness Y in this new tree use Z∪Y in the original problem. Earlier answers are unaffected. Later positive answers lift by P⊆Z and monotonicity, and the negative answers remain absent. If Q⊆Y is empty for K, then P∪Q is empty for H. Taking Q as large as possible gives the leaf condition by addition. The tree on no blocks is immediate.

It is enough to choose, for each inclusion-minimal input T with nonempty output, a winner in its output and in its **last represented block**. Take the union L of these winners over contained triggers. This has the same empty sets as H and L⊆H pointwise. The theorem applies if L passes the local test. For example it suffices that each block either has nonempty H-output on every internal triple or admits an order in which its winners have at most one later companion in each of their triggers. In the triple case a winning rule is already contained in every internal triple. In the order case fixing the earlier input can only shorten the triggers for the current block.

## What remains

The existence of trees with the leaf condition is a sufficient hypothesis. [C025](../research/claims/C025.md) precludes such trees for unrestricted contractions. The all-ranks count and the model conjecture remain open. The next issue is whether multiple skipped survivors depending on the same earlier yes can instead give sufficiently many actual rows by changing that earlier answer.

[Direct tests](../results/omission_rank_order.py) · [Output](../results/omission_rank_order.txt). Run `python3 -B results/omission_rank_order.py` with assertions enabled.

## Verification and formal scope

The finite checks cover all 160,227 increasing contractions on one through four labels in the natural order. On four labels 76,557 pass (1) and 128,947 pass (2). For the latter the program takes both branches of every legal question and verifies the leaf condition as well as counts after truncation and reset. An independent recursion trying all questions tests existence of a tree satisfying the leaf condition for all maps of loss at most two through four labels. Further checks use all cyclic lengths from three to m−1 through nine labels and 324 ordered-block instances on seven labels. These combine all triple choices on four labels with a directed triangle and four choices of additional dependencies. There is no search cap, random seed or solver.

[OmissionOrder.lean](../standalone/OmissionOrder.lean) uses predicates for subsets. In `Independent.OmissionOrder`, `Test` assumes an increasing contraction and (2) on the ground list. A map defined only on that ground set extends by ignoring outside labels. `Cap` bounds empty-input size, equivalent to bounding loss since H(X∖H(X))=∅. The list has no duplicates and is pairwise ordered by the given relation. No comparisons off the list are required. Theorems `test_of_unique` and `test_of_rules` give the two sufficient tests in the opening section.

The inductive predicate `Plan` tracks the remaining scan order, the allowed input and the previous yes answers. The alternatives require the skip or question to be legal. Theorems `ordered` and `forced` give the plan and tree through depth k with k+d≤m. `Rows` requires an all-negative row and compatible rows at complements of lists of fewer than k no labels. For k=m−d these are precisely the large inputs, with repetitions of no labels harmless. Theorems `bound` and `first_label` count entries even when lists have repetitions or extra rows. Taking the distinct rows once gives the stated counts. At depth k+1 the latter identifies the first full-input survivor and proves at least 2^k entries on either side.

The variable-depth refinement, ordered-block composition, cyclic examples, separate actual-output test and application to complements of assignment values are ordinary arguments.

Two independent readings passed on base `46c47a3a9e2ed235f845015da4a51ceee6228cea` with Lean source blob `35829229`. An early statement identified the order but its conclusion did not specify the first label. The final `Plan.first` and `first_label` do. A repeated insertion matched three similarly named lines in the initial audit file. Its report printed each new declaration three times. The exporter already took each root once. We removed the two repeats, then verified one report per new name on the corrected source. An attempted check on a partial module cache lacked Result. The fresh-directory run supersedes it.

Clean `python3 standalone/check.py` on Lean 4.36.0, with Audit.lean `1c14d69b` and check.py `2b0678a4`, passed 1,345 exact checks and both kernels, 7,285 declarations. Export SHA256 `6f4e061d9080d20c72644f0c58ce56d0bf773658a5f63653f06dd8adc05b8c54`. All 1,323 earlier policies are unchanged. Of 22 new roots ten require no axioms, three require propositional extensionality and quotient soundness, and nine also require choice.
