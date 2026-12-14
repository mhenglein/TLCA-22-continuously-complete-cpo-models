# How many omissions have a free witness?

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs

## A sharp obstruction at every rank

On V of size m take an increasing contraction H of loss at most m−k, for k≥1. Write

    h(S)=H(V ∖ S),     C(S)=V ∖ h(S).

Thus h decreases with S, avoids S and is nonempty for |S|<k. Say x∈S is free in S if x∈h(S−x). Call S free if all its members are free. Equivalently V ∖ S is [good for H](../research/approaches/A019.md#a-failed-strengthening-of-the-erasure-argument). We count distinct h-values on free S. An occurrence of x in one of them is an omission of x from the corresponding proper C-value.

**The best universal lower bound for the largest occurrence count on free inputs is exactly k.** This holds even if one counts only the free inputs of size less than k for the lower bound. In the sharp examples at k≥3, every label occurs in exactly k values there and in exactly 2^(k−1) values on all inputs. Every singleton occurs as an h-value, so every coatom is a C-value.

In fact for j≥0, even allowing j members of S to fail freeness in these examples gives at most

    ∑_{s=0}^{j+1} binom(k−1,s)

occurrences per label. For any fixed ε>0, j≤(1/2−ε)k thus loses an exponential factor for large k. This concerns unrestricted assignments. The examples have many labels and their singleton C-values are large. They do not give counterexamples under the extra hypotheses of [C030](../research/claims/C030.md).

### Lower bound

It suffices to work with h(∅)=V. Otherwise use W=h(∅) as the label set and restrict h to S⊆W. Values lie in W and freeness is unchanged there. Also |W|≥k since h(W)=∅. The empty input proves the result for k=1.

Write L_x=h({x}). The intersection of all these rows is empty. Any k−1 rows intersect, since they contain h on their set of indices. Hence there are at least k distinct rows. None equals V. Take k−1 different ones and a label in their intersection. They and V witness the k occurrences. In fact at least k labels can be obtained by this argument. If a set of at most k−1 labels contained all the possible choices, take one row missing each of these labels and extend to k−1 distinct rows. Their intersection gives another choice.

### Construction

For k=1,2 take the identity H on k labels. Now fix k≥3 and put r=k−1. On p vertices choose a tournament and a surjection b from the r-subsets to the vertices such that

    every member of T points to b(T).

In particular b(T) is outside T. Here is an existence proof for all sufficiently large p. In a uniform random tournament a specified r-set has no such vertex with probability (1−2^(−r))^(p−r). Multiply by binom(p,r) to bound the chance of any failure. Also the probability that a specified indegree D is below (p−1)/4 is at most 2^((p−1)/4) (3/4)^(p−1) by taking the mean of 2^(−D). Both error bounds, the latter multiplied by p, tend to zero. Each vertex then has more than p eligible sets T among its predecessors for large p, since r≥2 is fixed. Choose one as yet unused T for each vertex, then finish arbitrarily. The common-neighbor property with reversed arrows is the classical tournament property S(r,1). See [Moon, *Topics on Tournaments*, §11](https://mirrors.xmission.com/gutenberg/4/2/8/3/42833/42833-pdf.pdf#page=44).

Use **the r-subsets themselves as labels**. For S a set of labels write b[S] for its set of vertices. Set

    h(S) = {T : b[S] ⊆ T}      if |S|<k,
           ∅                     otherwise.

This avoids S since T does not contain b(T). It decreases, and is nonempty throughout the short inputs, proving the loss bound. For each A of at most r vertices the row of all T containing A occurs by surjectivity. Its intersection as a family of r-subsets is exactly A. Consequently the nonempty rows are distinct for distinct A, and a label T occurs once per subset of T. Taking A=T gives its singleton row.

If distinct labels T,U were both free in S, we would have b(U)∈T and b(T)∈U. This would give opposite arrows. Thus the free inputs are exactly ∅ and the singleton inputs. They see precisely 1+p rows. Each T belongs to the full row and to the r rows for its vertices. With at most j failures, |S|≤j+1, which proves the binomial estimate. For the exponential comparison take any q strictly between 1/2−ε and 1/2 with q>0. Eventually j+1≤qr. In the binomial expansion of (q+(1−q))^r each individual subset of size at most qr has mass at least (q^q(1−q)^(1−q))^r, strictly larger than 2^(−r) by an exponential factor.

Thus a proof finding one label with 2^(k−1) occurrences must in general use values without free witnesses. The number of distinct values without reference to a label is a separate question.

## When the coatom rows suffice

Retain the normalization h(∅)=V and suppose k≥2. Partition labels by equality of L_x. Make a directed graph on these p nonempty classes with a→b if the row of class a meets class b. There are no loops, since L_x avoids every label with the same row. Suppose each vertex has at most r neighbors with arrows in **both** directions.

If k≥r+2 then

    p ≥ r−1 + 2^(k−r−2) (k−r+1).                              (1)

In particular k≥2^(r+2)+r−1 and k≥r+2 suffice for at least 2^k outputs on free inputs. More generally let h₀ be any integer from 1 to k−1. The maximum number a of coatom rows containing one label satisfies

    m binom(a,h₀) ≥ binom(p,h₀) f(k−h₀),

where f(s) is defined below. The full row gives one more occurrence. For example if m≤bp with b≥1 and k≥b·2^(r+2)+r−1, k≥r+3, the choice h₀=1 gives a+1≥2^(k−1). The construction above shows why the multiplicity of labels per class matters.

For A a set of vertices let B(A) be the classes met by the intersection of their rows. Use V for the intersection of no rows. For 1≤s≤k let f(s) be the minimum of |B(A)| over |A|≤k−s. In particular f(k)=p. We have f(s)≥s. Otherwise adjoin all the classes in B(A) to A. This would give at most k−1 rows with empty intersection. Each of the binom(p,h₀) intersections contains at least f(k−h₀) labels. Counting incidences with these labels gives the displayed inequality for a.

Fix such A and write B=B(A). For s≥2, adjoining any v∈B to A leaves at least f(s−1) classes in B to which v points. A vertex of minimum outdegree inside B has at most (|B|−1+r)/2 such arrows by counting pairs. Therefore

    f(s) ≥ 2 f(s−1)−r+1.

Moreover if f(s−1)>r, we have f(s)≥k. Otherwise for some A the corresponding B has at most k−1 vertices. Take a vertex x whose class meets the intersection of the rows of B. Each vertex of B points to x. Adjoining x to A forces x to point to at least f(s−1) members of B, contrary to the reciprocal degree. This adapts [E. and G. Szekeres' argument as presented by Moon, Theorem 16 and corollary](https://mirrors.xmission.com/gutenberg/4/2/8/3/42833/42833-pdf.pdf#page=45) to rows that can intersect part of a class, and permits reciprocal edges. Start at f(r+2)≥k and iterate the recurrence to obtain (1) and its version with k replaced by s only in the exponent. This proves the stated sufficient conditions.

## The total number on free inputs through rank three

For k≤3 at every loss, there are at least 2^k distinct values h(S) with S free. Here S can have size k or more. Use the normalization above. The case k=1 uses ∅ and any singleton. For k≥2 every singleton is free. Write t for the number of different coatom rows L_x. At k=2 only t=2 needs attention. The two rows A,B are disjoint and nonempty. For x∈A,y∈B we have L_x=B and L_y=A. The pair {x,y} is free and gives the empty row, completing the four.

Take k=3 and suppose there are at most seven values with free witnesses, so t≤6. Any two coatom rows meet by the loss bound. Let L₁,…,L_p be the **inclusion-minimal** coatom rows. They too have empty total intersection, so p≥3. Partition the labels into classes C_a by choosing an a with L_a⊆L_x for each x, making the same choice for equal rows. This is a coarser partition than in (1). Then L_a avoids C_a. Call a class plain if all its labels have row L_a. At most t−p classes are nonplain. Let h′≤6−t count the new rows on free inputs, meaning those other than the full row and the t coatom rows.

Put a→b if L_a meets C_b. Every two vertices have a common out-neighbor. Hence each vertex has at least two out-neighbors, and each of them points to another in the same out-neighborhood. In particular if there are just two they are a mutual pair. If there are no mutual pairs then each outdegree is at least three, requiring p≥7. At p=4 the eight required arrows force at least two mutual pairs.

For a mutual pair a,b take any x∈L_b∩C_a and y∈L_a∩C_b. Then {x,y} is free since x∈L_y and y∈L_x. Its row is nonempty and properly contained in each of L_x,L_y. Thus it is new if either of those is minimal.

When a is plain and h′=1, the single new row Z avoids both C_a and C_b. It avoids C_a by inclusion in L_a. A z∈Z∩C_b would lie in L_a, so choosing y=z would give the same row and yet omit z. Even when h′>1 there is a new row for this pair avoiding both classes if b has at most two different coatom rows. Choose y with L_y=L_b if possible. Otherwise every y in L_a∩C_b has the same other coatom row, which excludes all such y.

* **t=6.** There are no new rows, so both ends of every mutual pair must be nonplain. At p≥5 this is impossible. At p=4 two nonplain vertices do not suffice for two mutual pairs. At p=3 all pairs are mutual and each class must have exactly one other row R_a besides its minimal row. Each L_a meets both other classes only in labels with the other rows, since using a minimal row would give a new value. But R_a∩R_b then cannot contain any minimal row. Each minimal row contains a label having row R_a or R_b, and each coatom row avoids all labels with that row. Hence a mutual pair yields a new row after all.
* **t=5.** At most two classes are nonplain and some mutual pair has a plain endpoint. Thus there is exactly one new row. Choose a class u it meets. Each mutual pair with a plain endpoint avoids u, and each of its plain endpoints points to u. For p=3 the two pairs incident with a plain vertex cannot both avoid u. For p=4,5 at most one vertex is nonplain, so u is in no mutual pair. It has at least two out-neighbors, none a plain endpoint of a mutual pair. At p=4 this leaves at most one plain vertex available, hence at most one mutual pair, too few. At p=5 everyone is plain, and u must have at least three out-neighbors since two would be mutual. At most one possible endpoint remains.
* **t=4.** At p=3 each pair is mutual with a plain endpoint and gives a new row supported in the remaining class. This needs three new rows. At p=4 all vertices are plain. Choose a class meeting each new row and extend the resulting set to a pair z,w. Every mutual pair must point jointly to z or jointly to w. Hence z,w are not mutual. Suppose z does not point to w. Then z has no mutual pair, so its two out-neighbors are the other vertices a,b and these are mutual. Neither points to z. Thus both point to w. The vertex w cannot point back to either of them, since this mutual pair would have to point jointly to z. This leaves w at most one out-neighbor.
* **t=3.** All three classes are plain. For {i,j,l}={1,2,3}, put A_i=L_j∩L_l, a nonempty subset of C_i. Missing one label from each of A_j,A_l gives a free pair with a nonempty row in A_i. Only three new rows are available, so that row must always be the same Z_i. Choose x_i∈Z_i. The triple of these labels is free by the pair choices, and its row is empty by disjointness. This gives an eighth row.

## Why a half-size induction fails

Let M count the distinct h(S) on free S. Fix i as a missing label, using h_i(S)=h(S+i) on V−i. An inductive proof for M would follow if some i always gave M_i≤M/2 for the corresponding count on h_i. Even when h(∅)=V and C fixes every singleton, this can fail for all i at once.

Use seven labels modulo seven. Define C(S) by adjoining to S all the indicated labels whenever a pair on the left is present, using every cyclic translate. Test the pairs in S itself, with no iteration.

    {0,1}  →  {3}
    {0,2}  →  {1,5}
    {0,3}  →  {2,4}

This map is increasing and extensive. The minimum size attaining V is three, for instance {0,2,4}. For an input S call i∈S a defect if i∈C(S−i). There are exactly 29 free inputs, the sets of size at most two. They give 22 distinct outputs. On the restriction missing i one counts the original inputs containing i whose only possible defect is i. There are 12 and their values are all different, giving **12>22/2** at each label. The full image has size 30.

For clarity the following table lists the orbits of triples by a representative integer mask (bit j has weight 2^j). Larger inputs cannot be free, and no four-set has only one defect, since each of its triples would have to contain a defect and any single label can be avoided.

| Triple | C-value | Defect mask |
|---:|---:|---:|
| 7 | 63 | 2 |
| 11 | 95 | 8 |
| 13 | 63 | 4 |
| 19 | 123 | 2 |
| 21 | 127 | 1 |

Take b≥3 independent copies and reset C to the full set at size 3b and above. This has rank 3b. Freeness is tested within blocks before resetting. A reset can only add defects. All free inputs and all the witnesses for the restrictions have size at most 2b+1, below 3b. The counts are therefore 22^b and 12·22^(b−1) even after the reset. The free outputs themselves already exceed 2^(3b). This refutes just the inductive step.

An input-only version asks whether at least one of the restrictions has at most half as many free **inputs**. Equivalently, mark each upward edge S to S+i when i∈C(S). Marks persist on parallel edges above it. Free inputs are sources. The seven-label example gives 12≤29/2.

**This input induction also fails.** Take the [two groups of five](../research/approaches/A040.md) in extensive notation. When two or more labels are selected in a group, add the entire opposite group. The sources are the pure sets and the pairs meeting both groups, giving 32+32−1+25=88. With i fixed selected, if there are no other selected labels in its group, take any choice from the opposite group. If there is at least one further selected label in its group then the opposite selection must be empty. These give exactly 32+15=47>44 sources on every such face.

Even a growing number of fixed coordinates can fail together. Use groups of size n and threshold b=⌊n/16⌋ for large n. The least generator size is 2b. The number of sources is

    G = 2^(n+1)−1 + (∑_{j=1}^{b−1} binom(n,j))² = 2^(n+1)+o(2^n).

Indeed the sum is at most (3n/b)^b by expanding (1+b/n)^n, and 48²<2^16. Force a and c labels in the groups with 1≤a+c<b. One may vary either group arbitrarily with the other held at its forced set. Thus the face has at least 2^(n−a)+2^(n−c)−1 sources. Multiplying by 2^(a+c) gives at least 3·2^n−2^b>G. No reset is assumed here. Even a positive result on absolute source counts would leave collisions of their values to be addressed.

## Checks and remaining gap

Run `python3 -B results/omission_rank_free.py` with assertions enabled. [Code](../results/omission_rank_free.py) · [Output](../results/omission_rank_free.txt). The controls use explicit tournaments on seven and nineteen vertices, check the coatom arguments on small maps, and evaluate the seven-label example and its short-input restrictions directly. A search by random changes suggested the last example. The checks need neither the search nor a random seed.

The all-ranks count on good inputs for one map is open. At an arbitrary rank, can one count enough additional distinct values on free sets once many pairs of coatom classes have arrows both ways? A failure for the free-input count would still require a separate argument for the full image and [the model minimum](../research/approaches/A040.md#model-scope).
