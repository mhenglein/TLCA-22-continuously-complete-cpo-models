# Completing a rank-three slice

[Source](cloud-check-22.py) · [Project](../README.md)

Run `python3 -I supplements/cloud-check-22.py` from the repository root. Assertions must be enabled. The finite enumeration does not verify the proposed general argument.

## Original research note

The original checks below describe the development layout. Use the command above for this edition.

Ordinary proofs for #174, claim 7693294287.
Base cb75e79a517d7e14c90500df4804713d32f62bfa. Original handoff on the stated base.

## Boundary and extension

Use A038 and C030 §1. Write V = Z ⊔ K with sizes d and k, k ≥ 3.
On all subsets take increasing H(A) ⊆ A with |A ∖ H(A)| ≤ d,
zero through size d. Thus C(S) = V ∖ H(V ∖ S) is increasing,
extensive and proper for |S| < k including ∅, full otherwise.
Conversely properness gives loss ≤ d since H(A ∖ H(A)) = ∅
by containment and monotonicity (C031 §1.1).
Count distinct H values including ∅, one more than proper C values.
Occurrences in that image count distinct proper C omissions.

For any increasing slice Y(U) ⊆ Z ∪ U on U ⊆ K with Y(∅) = ∅
and |Y(U)| ≥ |U|, put H(A) = A ∩ Y(A ∩ K) above the cutoff.
Both factors increase. Loss is bounded by that at Z ∪ (A ∩ K).
Resetting small inputs to ∅ preserves inclusion and the slice.

For the prescription Y(K) = V and Y(U) = Z on nonempty proper U,
the exact feasibility condition is d ≥ k−1 by testing |U| = k−1.
Three slice values are minimal with these endpoints since singleton
inputs there give nonempty outputs strictly below V. For d ≥ k,
dropping the top requirement allows constant Z on all nonempty U.
Fixed singletons are extra and incompatible since C({i}) = K for
i in K.

## Every completion at d = k−1

Write A = B ∪ U with B ⊆ Z and U ⊆ K. Proper U forces H(A) ⊆ B
by comparison with Z ∪ U. At |U| = k−1 loss forces equality.
Hence H(B ∪ K) = B ∪ L(B) with L increasing into subsets of K,
L(∅) nonempty by loss and L(Z) = K. Every such L works by using
B on proper rows above cutoff (loss ≤ k−1), with zero below.
The full row loses ≤ k−1 and dominates.
Exactly 2^k outputs occur. Each Z label occurs 2^(k−1) times,
each i in K once per B with i in L(B), hence 2^(k−1) for i in L(∅).

At k=3 the smaller proper rows are fixed by cutoff or prescription.
Given |L(∅)| = j, each singleton B independently has 2^(3−j) choices.
Summing over nonempty initial sets gives 48+12+1 = 61 completions.
Independent membership choices give all triples of K counts from
1 to 4 with maximum 4. TABLE uses L ≡ K.

## Exact reduction for all d ≥ k−1

The minimum extended image equals the unrestricted rank-k minimum
on d+1 labels. First compress to Z plus a marker x with loss
r = d−k+1. Choose a fixed (k−1)-subset T of K. Set

    G(B)     = H(B ∪ T)
    G(B + x) = H(B ∪ K) with any nonempty K-part replaced by {x}.

This increases, contracts, vanishes through r and fixes Z and top.
G(B) lies in B and loses at most r. With x retained use G(B)
as a lower bound on the Z-part. Without x the original loss pays
for all k missing labels. Image size and each Z count cannot grow
under this single collapse on selected outputs.

Conversely for such a G use G(B) on proper rows and G(B + x) with
x expanded to K on the full row. Loss increases by at most k−1,
also when x is absent. Expansion preserves inclusion across rows.
Reset through d. Both prescribed endpoints and intermediate values
follow from the fixed sets. Recompression recovers G since cutoff
only resets corresponding selected inputs of size ≤ r downstairs.
Thus expansion preserves size and Z counts and copies the marker
count to every K label.

The fixed sets cost nothing at the minimum. Start on d+1 labels.
If b ≠ a belongs to C({a}), first replace each short output C(S)
by {i | C({i}) ⊆ C(S)}. This is increasing, contains S, lies in
C(S) and depends only on that output. Now the old ground set minus
b is impossible as a value since it contains a but omits b.
Restrict inputs to avoid b and remove b from outputs. Properness
survives and neither step increases image size. Repeat until all
singletons are fixed. At least k labels remain by properness.
Empty input is now fixed too. In the dual, top and each coatom
are fixed. Pad back to d+1 by replacing one label by a block,
testing presence only when complete and expanding it on output.
This preserves inclusion and adds at most block size minus one
to loss (an incomplete block loses at most that many). Reset small
inputs as before. Top and the coatom missing a different, unexpanded
label x remain fixed as d > r. Relabel and inflate. Direct deletion without recoding need not
work since containing a in an output need not force b there.

Thus a sharp bound for these slices at every excess is equivalent
to the general rank-k bound.

## Next excess and omissions

At d=k, G loses at most one. C016 gives ≥2^k outputs, sharp by
the reduction and C(S) = S plus one fixed label on k+1 labels.
Moreover at least k−1 labels in Z each occur ≥2^(k−1) times.

Indeed choose one retained winner per pair on k+1 vertices.
Call a set good if each outsider beats some member. G is injective
on good sets (C016, standalone/Tournament.lean, Games.recover).
For a vertex z winning at least once, bipartition the rest into S,T
allowing empty sides. If S contains no victim of z, all S beat z
and T contains a victim. If S + z is not good, some w in T loses
to every member of S + z. In either case T + z is good and retains z.
Otherwise S + z works. These 2^(k−1) unordered splits yield distinct
good inputs since the selected side determines the split.
At most one vertex wins nothing. Transfer the Z counts by compression.
The loss-two analogue fails in general. In two_loss() bit 8 wins
input 25 but occurs in just 8,25,31, below four. This map fixes
top but no coatom. Next test whether all but two labels meet the
threshold 2^(n−3) on n labels at loss two.

## Replay

Run python3 -I research/cloud-check-22.py (3.12.14, no seed or cap).
Cover recursion tries every legal mask. Independent dual enumeration
chooses singleton then pair values and compares histograms and profiles.
All 61 tables pass all inclusions on 32 inputs and dual checks on 16.
At k=d=3 only the compressed class was enumerated, 1811 maps,
45 minimizing at eight. No Lean claim or general solution.
