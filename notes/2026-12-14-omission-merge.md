# Merge two labels to remove one loss

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs

## A test on the original assignment

Let m=k+d, k,d≥1. On subsets X of V with |X|≥d+1, take an increasing rule H with ∅≠H(X)⊆X. These are the large inputs. In the [assignment problem](../research/approaches/A040.md#target-and-route) these outputs are precisely the sets of omitted labels. For each d-set P let

    B(P) = P ∩ ⋂_{i outside P} H(P+i).

Call P exceptional when B(P)=∅. Suppose two different labels x,y together meet every exceptional d-set. For d=3 there are at least 2^k−1 distinct large outputs and **at least k labels each belong to 2^(k−1) or more distinct large outputs**. This handles any number of triples through x or y. Fixed deletion of a triple attains equality. The [other loss-three argument](2026-12-14-omission-three.md) also covers long matchings, where two labels need not suffice.

## Recovering the small inputs

A good d-set P is one for which i∈H(P+i) for every outside i. If one exists, vary all nonempty outside selections with P present. The entire outside selection is visible by monotonicity. This gives both conclusions without the transversal assumption.

Otherwise, extend H to each nonexceptional d-set P by a singleton from B(P). Use the empty set for all other small inputs. This gives an increasing contraction of loss at most d. Any d+1 lost labels would contradict the nonempty output on those labels. For every nonexceptional P there is some j outside P with

    H(P) ⊆ H(P+j) ⊆ P.

The first inclusion is the choice of B(P), the second the failure of goodness. Thus the large outputs together with ∅ meet every interval [H(X),X] of the extension. In particular every packing of t disjoint intervals gives t−1 or more distinct large outputs. If the intervals all force a particular label, they give t large outputs containing it. This transfer holds for arbitrary loss.

## The quotient

In any increasing contraction losing at most d, suppose every empty d-set meets {x,y}. Write p for a new label replacing both. Expand an input with p by including both x,y, and an input without p by including neither. Return the old output, merging x,y to p whenever either occurs. This defines an increasing contraction K on m−1 labels. It loses at most **d−1**. Indeed a d-set containing p expands to size d+1, and one avoiding p is a d-set disjoint from x,y. Both have nonempty output. The lost part of any input has empty output, proving the claim.

Every forced tree for K lifts to a tree on the expanded inputs allowing the single question whether at least one of x,y occurs. The answer is valid on every point of the original interval, since merging is increasing. In particular disjoint intervals lift. More generally every point cover pushes forward by adding masses of points identified under the merger. For a full-cube contraction, even the actual image of K is contained in the merged image of H. This last observation by itself would not justify counting just the original large outputs after the extension.

## Obtaining the last occurrence

Take d=3. The [loss-two tree theorem](2026-12-14-omission-tree.md#the-theorem) gives depth k in K. The lifted intervals yield the full count. At least k labels are viable as first question and every viable label except p gives 2^(k−1) intervals forcing that original label.

If fewer than k original labels were obtained, exactly two unmerged labels u,v fail as first questions. The same theorem gives K({u,v,t})={t} for every t outside {u,v}. For t=p the corresponding original input is {u,v,x,y}. Some fixed member of {x,y} survives on that input. Keeping these four labels and varying the other m−4 labels gives 2^(m−4)=2^(k−1) different large outputs containing this member, since every selected outsider survives by the same conclusion for t≠p. This supplies the last label, also when k=1. It gives disjoint intervals even for the full-cube statement.

The result therefore holds for the actual omissions. The hitting condition is sufficient, and the following refinement goes further.

## A weaker test

Here is a refinement for the assignment at any d≥1. For each d-set P disjoint from {x,y}, require a label i in **all** of

* P and H(P+x+y),
* H(P+t) for every t outside P+x+y,
* some actual large output contained in P.

The last requirement is existential. The input giving that output need not contain P. When the pair meets every exception and no d-set is good, the test works with i∈B(P) and the failing-outsider output. But a common label in H(P+x) and H(P+y) is no longer needed.

Define K on the merged cube to be empty below size d. On these d-sets P set K(P)={i}. On all other sets of size at least d use the merged output of the expanded input, which has original size at least d+1. This is still increasing since the immediate extensions of P are exactly P+p and the sets P+t in the test. It has loss at most d−1. All its intervals are met by the merged large outputs together with ∅. The depth and occurrence conclusions at d=3 follow as before. In the last-label argument for t≠p, it is K({u,v,t})={t} that forces t to survive upon adjoining x,y, by monotonicity in the merged cube.

A triple P in the test need not admit a nonempty monotone extension before merging.

## Evidence and next question

Run `python3 -B results/omission_rank_merge.py` with assertions enabled. [Code](../results/omission_rank_merge.py) · [Output](../results/omission_rank_merge.txt).

The script checks 1,440 tables, with repetitions possible. It uses deletion of each fixed triple on four through nine labels, all nonempty choices on the full four-label input, all 1,024 choices of one winner in each four-set on five labels, and 48 designed examples per size on six through nine labels with seed 142203. The designed tables treat the first two bits as the pair and choose a witness on every disjoint triple. Every four-set not meeting the pair keeps all of those witnesses from its triples. One four-set extending each such triple by a member of the pair keeps that witness alone. The other four-sets choose arbitrary single winners. Larger inputs return the union of the four-set outputs.

For every table the code counts actual large outputs and occurrences directly. For all 14,093 passing pairs it constructs K, tests loss, monotonicity and interval coverage, and determines viable roots by trying both answers at every question. The last-label argument is checked on 8,307 of these pairs. In 186 tables the weaker test works despite the lack of a good triple or a pair meeting every exception. The log gives one such seven-label table by listing each four-set and its output, using bit masks. These finite controls check the transfer. The result at arbitrary rank uses the [loss-two root theorem](2026-12-14-omission-tree.md#the-theorem).

**Open.** If three labels together meet all exceptional triples, can one still reach the full count? Merging all three removes two labels, but an input avoiding the merger is guaranteed nonempty only at size three, so this argument alone loses a rank.
