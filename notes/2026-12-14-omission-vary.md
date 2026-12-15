# Varying the inputs at unselected positions

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proof

Here is an additional constraint from agreement at identical inputs, discarded by the [reduced function](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/de12d44c11d56090a48ecf878638609ed8fc378d/notes/2026-12-14-omission-feedback.md). It allows deleting dependencies even when all the original choices depend on one another.

Use k≥1 positions with nonempty alphabets X_i of labels. For every tuple x let f_i(x) be a label in X_i omitted by C on the set of the other labels, independent of x_i. Here C is increasing and extensive, proper below input size k, and V on larger inputs. Draw j→i when f_i can change with x_j alone.

Choose one label z_j in each X_j. Delete an arrow j→i if the following holds.

> At every fixed setting of the inputs other than i, varying x_i allows f_j to take the value z_j.

For several arrows deleted out of j the **same** z_j must work. An induction may make fresh choices on a smaller problem. Call the arrows not deleted the remaining graph.

**Theorem.** If the remaining graph has no directed cycle, there are at least 2^k distinct answers and one label omitted by at least 2^(k−1) distinct proper answers. More generally it suffices that the positions admit an ordered partition into blocks with every remaining arrow between blocks pointing forward, and that inside each block the **original** graph becomes acyclic on deleting at most one position. Neither the block sizes nor the number of blocks are bounded. Other sufficient internal tests are given below.

For example, take any undirected graph. Let each response depend only on its neighbors and be surjective in each neighbor separately, with a constant response at an isolated vertex. Then all arrows can be deleted. Functions with a common value available on every such line need not be surjective. The theorem can also combine these interactions between blocks with arbitrary functions on directed cycles inside them.

## Why one can delete an arrow

A partial input specifies the labels at the active positions J. Its actual answer is C of those labels. At an active position i it contains the specified label. At an inactive i it omits **every** f_i(x) obtained by completing this partial input. Indeed adding all other positions except i to the input can only increase C. Different omissions in one answer can be justified by different completions. This is the step that uses more than a fixed tuple and its reduced response.

A local test will use just these requirements. A tree asks at a position i whether a particular label in X_i is present in the answer. Ask each position once per path. At each leaf require a partial input active exactly at the positions answered present. The specified active labels must be the labels asked there. At each inactive position, some completion must supply the asked label as response. No further assignment need be given for the local test. It also makes sense after fixing all inputs outside a set of positions. The resulting restricted functions still ignore their own input.

Within a block we may use any such tree test that works after fixing any subset of its inputs and all inputs in the other blocks. Under the hypothesis of the theorem this is automatic. The original dependency condition passes to restrictions. If acyclic, evaluate all positions in order and use their fixed labels throughout. If a single position i needs fixing, give it a temporary input, evaluate all others, and use its resulting response a as the first question. In the absent branch keep the temporary tuple, and in the present branch replace the input at i by a and evaluate the others again. Ask their evaluated labels in each branch. This is the [one-position argument](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/de12d44c11d56090a48ecf878638609ed8fc378d/notes/2026-12-14-omission-feedback.md#a-binary-question-at-each-position). Other hereditary examples include the [scalar affine test](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/de12d44c11d56090a48ecf878638609ed8fc378d/notes/2026-12-14-omission-scalar.md) when the original responses within each block have that form for all fixed exterior inputs.

## Composition

Take the first block, giving all later positions their provisional inputs z_j. Use the local tree. At a leaf, freeze at z_j just those later positions j that influence **some inactive** i in the block. Every such j→i was deleted, since no remaining arrow points backward. Ask about z_j at every frozen position. Either answer is possible for the tests. With presence, give it input z_j. With absence, leave it inactive. To justify the omission of z_j vary the input at the corresponding inactive i. This works with every choice at the other positions.

Use the tree induction on the remaining positions, holding the earlier active inputs fixed, completing inactive inputs arbitrarily in the first block and giving all frozen positions their provisional values. Remaining blocks may have shrunk, and empty blocks are discarded. The induction terminates with no positions, requiring just the empty partial input. Deleted arrows retain their property upon restrictions that keep both endpoints.

The first block's inactive requirements still hold. Use their local completions, keeping frozen inputs at their provisional values, even at frozen positions now inactive. Later positions left unfrozen cannot affect the corresponding response, by definition. Conversely the later block's requirements use its own completions and can keep all parameters used in the induction. These are legal completions of the same active input. This proves the full tree. Its first differing question separates any pair of leaves. Half the leaves omit the first label. The corresponding answers are proper and distinct.

### Weighted version

In each restricted block it even suffices to have a fractional packing of partial inputs of total weight 2 to the power of the number of remaining positions in that block. This means that for every proposed list of local subsets B_i⊆X_i, the weight of partial inputs passing all local presence and omission tests against this list is at most one. A tree gives unit weights at its leaves. The [simultaneous distribution test](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/de12d44c11d56090a48ecf878638609ed8fc378d/notes/2026-12-14-omission-scalar.md#one-input-distribution-for-every-active-set) can also give such weights.

For each first-block partial input repeat the construction, using unit choices on the frozen positions and multiplying weights by the inductive weights on the remaining positions. Every first-block input gains a factor 2 to the power of the number of later positions, regardless of how many are frozen. For a fixed list, each admitted first-block input permits at most one choice on the frozen positions and at most unit mass thereafter. This proves the packing bound. If the first block has half or more of its mass forcing omission of one fixed label, so does the product. Without that further condition the weighted argument here gives the total only.

## Scope and checks

The quantifiers cannot simply be changed to an arbitrary first question. With two binary positions let f₁(x)=x₂ and f₂(x)=1. Asking at position one about zero fails the local tree test. In its absent branch, if position two is active its input must be zero to permit the first omission. But if inactive at two, the second question would have to be about one. The first question about one at position one works.

[Program](../results/omission_rank_vary.py) · [Transcript](../results/omission_rank_vary.txt). Run `python3 -B results/omission_rank_vary.py` with Python 3.11 or later and assertions enabled. On all 4,096 binary three-position systems the singleton-block order succeeds for 4,080, including 3,592 with cycles. Of the successes, 2,240 need more than just deletion by surjective lines. A separate predicate uses direct sets of possible responses over completions. It constructs trees without consulting the graph and verifies the predicted first question. Twelve ternary two-block tests use seed 1742257. Their provisional all-zero first values also work in this sample, with the two-position example checking the limitation of that extra test.

A position can always use V initially with unrestricted dependencies. Existence of small blocks or a packing in the required restrictions has not been proved in general. The [vector obstruction](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/de12d44c11d56090a48ecf878638609ed8fc378d/notes/2026-12-14-omission-scalar.md#what-happens-before-elimination) uses an unselected position that can supply many different labels. The present proof explains how such variations help, without establishing a general recovery theorem.

**Open.** Can a fractional packing use these separate completions even when no single provisional label allows deletion of every required backward arrow?
