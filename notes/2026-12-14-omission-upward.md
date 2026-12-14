# All but two labels reach the omission target

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs

## The results

Let H be increasing on subsets of V, |V|=m≥2. Assume H(X)⊆X and |X∖H(X)|≤2 for every X. No reset of small inputs is required. Write H[F] for the set of distinct outputs on an input family F.

* **Matching.** For every upward F, |H[F]|≥|F|/4.
* **Omissions.** For m≥3 at least m−2 labels each belong to at least 2^(m−3) distinct outputs. In the [A038 formulation](../research/approaches/A038.md) with m=k+2, each of these k labels is omitted by at least 2^(k−1) distinct proper values. Indeed extend the assignment by the full value on inputs of size at least k, then complement both inputs and outputs. The empty output adds no occurrences.

Deleting a fixed pair shows sharpness for both results and for the number of labels guaranteed. To obtain an example after resetting the map to ∅ through size two, note that selecting both deleted labels realizes every old output even after the reset.

We strengthen both branches of the [loss-two proof](2026-12-14-omission-two.md). Choose one winner on each pair with nonempty output, saying the winner beats the other label. An empty pair has a common victim if both members beat the same third label. Let U consist of the inputs containing at least one empty pair. We prove the following for the same fixed choices simultaneously for every upward F.

1. If some empty pair has no common victim, |H[U∩F]|≥|F|/4.
2. Otherwise there is an upward family S of at least 2^(m−1) inputs with distinct outputs. In particular |H[F]|≥|F|/2.

An upward family with distinct outputs is called a selector in [A031](../research/approaches/A031.md). The second assertion uses the common-victim hypothesis. [C024](../research/claims/C024.md) rules out a selector of even a quarter of the cube in general. By [the matching criterion](../research/approaches/A030.md#upper-families-and-matching), the first bullet gives an assignment of every input to an output attained on a superset, with capacity four per output. Such assignments multiply on disjoint products. Thus arbitrary products of these maps satisfy the analogous bound with capacity 4^r for r factors.

## An upward selector in the second case

Say X is good for the chosen matches if every outsider beats a member of X. This condition is upward. At least one of each complementary pair of inputs is good. Indeed if both failed, the two failing outsiders could not beat each other, and a common victim of their empty pair would contradict one of the failures.

Let D consist of the good inputs whose outputs are duplicated by other good inputs. For X∈D choose such a partner Y. As in [the repair argument](2026-12-14-omission-two.md#when-every-empty-pair-has-a-common-victim) we have X=C∪P, Y=C∪Q where C=H(X)=H(Y) and P,Q are disjoint empty pairs outside C. The four cross matches alternate. Each member of either difference must beat someone in the other, which forces both differences to have at least two members and all four wins to use different matches.

A common victim of Q belongs to Xᶜ. It cannot lie in C because Q was lost on Y, and neither member of P is beaten by both members of Q. Thus Q⊆H(Xᶜ). Each i∈X survives on Q+i. This follows from the matches for i∈P and the two-loss bound on Q+i⊆Y for i∈C.

Consequently for **every** R⊇Xᶜ, if H(W)=H(R) then W⊆R. Indeed Q⊆H(R)⊆W, so every member of W∩X survives on W and belongs to R. The rest is in Xᶜ. Two inputs with this property cannot collide by mutual inclusion. No distinct good input can collide with such an R, since a proper good subset of R forces each added label to survive on R.

Take S to be the union of

* the good inputs contained in no member of D, and
* all supersets of Xᶜ for X∈D.

Both parts are upward and their union has distinct outputs by the preceding paragraph. If a good side of a complementary pair lies below X∈D its opposite lies above Xᶜ. Thus S meets each complementary pair and has at least half the inputs. For any upward F we have |S∩F|≥|S|·|F|/2^m by positive correlation. To see this, induct on m, starting with m=0. The absent and present slices have nondecreasing densities s₀,s₁ and f₀,f₁. The average of the products on the two slices exceeds or equals the product of averages by (s₁−s₀)(f₁−f₀)/4. This proves the second assertion.

## Counting with an arbitrary upward restriction

Prove unrestricted matching |H[F]|≥|F|/4 at m first, using the two alternatives below m. For m=2 the full input suffices for nonempty F. For m≥3 fix x, let F₀,F₁ be the absent and present slices of F, and put K(Y)=H(Y+x)∖{x} on the remaining labels. Here Y+x means Y∪{x}. If |K[F₁]|≥|F₁|/2, these outputs lift to distinct outputs and suffice since F₀⊆F₁. Otherwise the first alternative for K gives |F₁|/4 or more distinct projected outputs on inputs containing an empty pair of K. On adding x to that pair both losses are used, so x survives there and on all larger inputs. Thus these outputs lift with x present. Add the |F₀|/4 or more outputs from the restriction avoiding x. We may now use unrestricted matching through the current m to prove the first alternative.

### Two protected labels

On n labels, 2≤n≤m, take a further upward family G and labels a,b, possibly equal, satisfying

1. {a,b}∈G.
2. If H({i})=∅ then {a,i}∈G or {b,i}∈G.
3. Every empty pair lies in G.

Then |H[G∩F]|≥|F|/4. Induct on n. For n=2 use the full set when F is nonempty. When splitting at x, use the negative restriction and the positive projection K with required families

    G₀ = {Y ⊆ V−x : Y∈G},
    G₊ = {Y ⊆ V−x : Y+x∈G and x∈H(Y+x)}.

Once both have protected labels, the two counts add, with F₀,F₁, since the outputs separate on x.

If x survives on {x,y} and {x,p}∈G, with y,p different from x, then p,y work for G₊. Their joint presence ensures both requirements. For a K-empty singleton i, if x survives on {x,i} then adding p suffices. Otherwise {x,i} is empty, hence in G, and adding y suffices. Every K-empty pair was empty for H and uses both losses on adding x, so belongs to G₊.

If some unprotected x survives on a pair {x,y}, split at x. The old protected labels persist on the negative branch. If H({x})=∅, condition 2 provides p for the preceding observation. If x survives alone the old protected labels work also for G₊ since x always survives and K-empty singletons and pairs are H-empty.

Otherwise all pairs of unprotected labels are empty and belong to G. If a pair is missing from G, it consists of one protected label, say a, and an unprotected u. In particular a≠b, since otherwise {a}∈G. As u cannot survive on this pair and it is nonempty in output, a survives. Also H({u})=∅, so {b,u}∈G. Split at a. The positive observation with p=b,y=u gives protected labels b,u. They work on the negative branch too, since every remaining label other than b,u forms an empty pair with u.

If all pairs belong to G and x survives on some pair {x,y}, split at x. The negative branch has any two distinct protected labels and the positive branch has y,y. Finally suppose all pairs are empty. Every input of size at least two belongs to G. If F includes a smaller input, F also contains a pair, which gives the same empty output. Thus H[G∩F]=H[F], and unrestricted matching at n finishes the induction.

### Deletion in the first case

Follow [the deletion proof](2026-12-14-omission-two.md#counting-above-empty-pairs), with the chosen winners fixed. Delete any x winning a match and incident to an empty pair, provided some empty pair without a common victim remains. On the positive branch use G₊ above with G=U. Take p with {x,p} empty and y beaten by x. The positive observation gives protected labels p,y, hence at least |F₁|/4 outputs containing x. On the negative branch continue with F₀.

At termination either a unique empty pair P remains with every outsider beating at least one member, or the empty pairs are exactly all pairs in some set B of at least two labels that never win a match. To verify the split, two inactive endpoints give a pair preserved by deleting any active endpoint. With at most one inactive endpoint choose a pair without a common victim incident to that endpoint if it exists. Every endpoint outside the chosen pair could have been deleted. In the unique-pair case all outside matches with P exist, and P has no common victim.

In that case |F∩↑P|≥|F|/4 since adjoining P maps F into this family with fibres of size at most four. The inputs here are distinguished by their traces outside P. In the other case fix any outside selection Z. Project H(X∪Z) to B for X⊆B and use F_Z={X⊆B : X∪Z∈F}. The required family of inputs of size at least two in B has any two distinct protected labels. Thus we get |F_Z|/4 or more projected outputs there. These inputs contain an original empty pair and reveal all of Z, since every outside label beats every member of B. The counts add over Z. Reversing the deletions proves the first assertion.

## No three labels can all fall short

Let H be an increasing contraction losing at most two on m≥3 labels. Call x low if it belongs to fewer than 2^(m−3) distinct outputs. **At most two labels are low.** This is sharp by deleting a fixed pair.

For x form K_x(Y)=H(Y+x)∖{x} and G_x={Y:x∈H(Y+x)} on the other m−1 labels. If a pair is empty for K_x, both losses are spent there, so its entire upper cone lies in G_x. In particular if x is low, the no-common-victim case for K_x is impossible. Choosing a survivor on each nonempty pair, every empty pair has a common victim. By the upward selector in the second case above,

    |K_x[G_x]| ≥ |G_x|/2.

The left side is exactly the number of outputs containing x. Thus a low label x has |G_x|<2^(m−2).

Put an edge ij in W_x when x survives on {x,i,j}. **For low x, if two edges of W_x meet at y, every edge must contain y.** Indeed a fair set of other labels conditioned on containing y includes one of the two edges with probability 3/4. Conditional on omitting y it includes any fixed edge avoiding y with probability 1/4. Together these would put at least half the inputs in G_x, a contradiction.

Suppose B={x,y,z} consists of three low labels. Some t outside B must fail to survive on B+t, since otherwise all inputs above B have distinct outside traces and contain any fixed winner of B. A winner exists by the loss bound. We use the following observation.

**If x never wins on a triple avoiding y, then y cannot win on B.** Suppose otherwise. On V∖{x,y} choose a tournament by taking a winner other than x on each triple {x,i,j}. Let D be the labels z beats. If D is empty every outsider survives on B plus that outsider, already excluded. Otherwise take x,z, optionally y, an arbitrary selection R from the labels beating z, and a selection S⊆D such that every member of D outside S beats someone in S, called tournament-good. Every member of R survives. Also z survives since S is nonempty and z beats all of D. The presence of y on the output distinguishes its two choices. On D the trace contains all pair winners in S and lies in S. By [C016](../research/claims/C016.md) at least 2^(|D|−1) such S are good and their traces are distinct. This gives at least 2·2^(m−3−|D|)·2^(|D|−1)=2^(m−3) outputs containing z, impossible.

If two labels x,y both win on B, choose t outside B failing to survive on B+t. On {x,y,t} one of x,y wins, say x. Now W_x contains yz and yt, so all x-wins require y. This contradicts the observation. Thus rename B={a,b,c} with H(B)={a}.

The pair bc is empty for K_a, so it has a common victim t. Hence b wins on {a,b,t} and c on {a,c,t}. Neither b nor c can win on another triple containing a. For example, two such b-wins force all b-wins to require a, impossible since a wins on B.

There must exist u outside B+t with a surviving on {a,b,u}. Otherwise every u there survives on {a,b,u}. Take the inputs {a,b,t}∪Z with Z arbitrary outside B+t and c optional. Each output contains b and recovers Z and the presence of c, giving 2^(m−3) outputs containing b. Similarly a survives on {a,c,v} for some v outside B+t. But W_a contains bc,bu,cv, three edges without a common vertex even when u=v. This is impossible, proving the claim.

The tournament observation uses the [earlier argument](2026-12-14-omission-core.md#why-a-winner-cannot-require-a-co-winner) with only the three labels in B assumed low.

## Evidence and limits

Run `python3 -B results/omission_rank_upward.py` with Python 3.11 or later and assertions enabled. [Code](../results/omission_rank_upward.py) · [Output](../results/omission_rank_upward.txt). No seed, solver or timeout. For every map of loss at most two on two through four labels the direct tests count low labels, choose the lowest bit in each nonempty pair output, check the applicable inequality on **every** upward family (24,274,306 tests), and verify the constructed selector when applicable. The six-label example from the preceding note gives a selector of size 36.

The all-ranks question remains open when the loss bound is arbitrary. For d≥3, if H loses at most d labels, can more than d labels each belong to fewer than 2^(m−d−1) outputs? Even a single label reaching the bound for every such map at m≥d+3 would suffice by [A040](../research/approaches/A040.md#model-scope).
