# Solving the choices simultaneously over a finite field

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proof and exact controls

Take the [position test](2026-12-14-omission-feedback.md). At rank k, each of k positions has a nonempty alphabet X_i of physical labels. On choosing a tuple x, position i can supply a label f_i(x)∈X_i omitted by C on the set of the other chosen labels. This supply is independent of x_i. The assignment C is increasing and extensive, proper below size k, with C=V thereafter. The alphabets can overlap.

Fix p positions P so that all remaining responses can be evaluated in order. For u on P, take x_P=u and fill the other positions R with their own responses. Write g_i(u)=f_i(x) on P. In particular R can be empty. For S⊆P∪R, the answer A=C({x_i:i∈S}) satisfies

    i∈S   ⇒   x_i∈A,                 i∉S   ⇒   f_i(x)∉A.                     (1)

Call i active if i∈S. The distinction between input and response on P is essential. On R they agree.

**Theorem.** There is no bound on p or k in the following test. Identify each alphabet on P with a finite field K. If g is affine over K then there are at least 2^k answers and one label omitted by at least 2^(k−1) distinct proper values. In fact one can force the binary answers on a fixed set of positions first, with any preassigned label in each. The result also holds with arbitrary dependence on lower digits as specified below, including affine maps modulo a prime power. It applies to the reduced g, even when the original functions used to compute it are nonlinear.

The full spectrum problem remains open. We show exactly why replacing the scalar linear part by arbitrary binary matrices between vector spaces cannot work using (1) and monotonicity separately at fixed u. Six positions already give just 56 relaxed rows and seven omissions per label. The example is attainable at a cut of a genuine assignment whose actual count is large.

## The simultaneous test

Partition P into L,T. For every input on T choose an extension u with g_i(u)=u_i on L. For every J⊆T require the map from the input on T to the following word on T to be bijective.

    z_i = u_i  if i∈J,       z_i = g_i(u)  otherwise.                       (2)

If this holds, fix **any** word z on T. For each J take the corresponding u and mark J active on T. Then (1) realizes exactly the prescribed presence and absence pattern on the labels z_i. In each case vary the active positions on L∪R freely. All those choices are distinguished by membership of their fixed labels in that extension. This proves the count, and every label in any X_i on T works for the omission bound. If T is empty there is a fully agreeing tuple and every one of its k labels works. A proof of this type automatically prevents two questions on a path from testing the same physical label since their opposite answers must be possible.

## The scalar proof

Write g(u)=Au+b, M=I−A. Choose a largest principal submatrix M_LL with nonzero determinant, allowing the empty matrix. Solve M_LL u_L=b_L−M_LT u_T, giving agreement on L. On the other coordinates u_T−g_T(u) has linear part

    D = M_TT − M_TL M_LL^(-1) M_LT.

All nonempty principal minors of D vanish. Multiplying such a minor on U by det M_LL gives the principal minor on L∪U of M, by block elimination. For (2) the matrix is the identity with the corresponding rows of D subtracted outside J. Its determinant is det(I−D) on the principal submatrix indexed by T−J. Expanding by rows gives 1, since all nonconstant terms are signed nonempty principal minors of D. Thus (2) is bijective.

More generally let each letter on P be a word of h≥1 digits over K. Write u[r] for the column of rth digits across P. Require only

    g(u)[r] = A u[r] + b_r(u[1],…,u[r−1])

with the **same** scalar matrix A at each digit. The offset functions can be arbitrary. The same L works. Solve for u_L one digit at a time with the lower digits already known. Conversely, given any z in (2), at each step we again know the offset and the matrix for that digit has determinant one. This reconstructs the unique input on T. Affine maps modulo a prime power have this form with the least significant digit first. The matrix is the reduction modulo the prime and all carries enter the offsets.

## One input distribution for every active set

On the extensions just constructed use the uniform input on T. Give each active set S its own copy of this probability measure. Any one answer can satisfy tests (1) of total mass at most one. Indeed for a fixed J=S∩T the word z is uniform by (2). Once u is given, the active bits on L∪R are determined at the proposed answer. If a_i is the fraction of X_i present there, the total charge is therefore

    ∑_{J⊆T} ∏_{i∈J} a_i ∏_{i∈T−J} (1−a_i) = 1

when testing just the requirements. This even applies to fractional covers, by summing charges against covering masses. By using a fixed z as before and taking only the tests with one particular letter absent, the omission count also holds by cover mass.

### Exactly when the distribution test works in binary

Consider arbitrary g on p bits. Here test all tuples of local subsets B_i of the two symbols for the positions on P. This allows independent local subsets even if the physical labels overlap. We ask for one probability distribution μ on u under which every tuple has charge at most one, using only (1). For a fixed u the number of possible active patterns on P is

    ∏_i (1 + [u_i∈B_i] − [g_i(u)∈B_i]).

Let D(u) consist of the coordinates of disagreement and let F(u) be the cube of strings agreeing with u on D(u). The desired condition is precisely that these cubes tile the binary cube fractionally. In other words, there are nonnegative weights on them summing to one at each string.

Indeed at singleton tests B_i={y_i} the product is 2^|D(u)| if y∈F(u), and zero otherwise. The average charge over y is one, so the upper bound requires equality at all y. This gives the tiling weights μ(u) 2^|D(u)|. Conversely sum a tiling over y and divide by 2^p to recover the normalization of μ. Empty or full B_i give a factor one, the average of the two singleton choices, so all other tests follow. Restricting to the tests with i inactive gives the full omission bound at a particular letter if g_i is that letter throughout the support of μ.

Even a function independent of its own input in each coordinate can fail this test. At four positions use the following values in binary mask order, starting at zero.

    6,0,14,8,12,0,12,0,2,0,15,9,8,0,13,1

Put unit mass on 0,2,9,13,14 and mass two on 7. Each F(u) receives at least half its size, as checked by direct enumeration. A fractional tiling would thus require mass at least eight but the total is seven. The gap persists exponentially on products by multiplying this certificate. Nevertheless the direct [question tree](2026-12-14-omission-feedback.md#a-binary-question-at-each-position) works on this function. The distribution test demands more uniformity than necessary.

## Arbitrary vector linear parts can lose almost the entire exponent

Use p positions whose alphabets are separately named copies of the p-bit words. Write b_i for bit i of u_i, and let b be the resulting word. Write e_i for the ith unit vector. Use the binary affine rule

    g_i(u) = b + e_i.

Consider just increasing answers at each fixed u satisfying (1) on P. For a family of cells D⊆{0,1}^p, each cell defines one row. In position i include the letters x with x+e_i outside D. A row serves **every active set** at u if D contains b and avoids the p words u_i+e_i. Each of those words differs from b in at least bit i.

For p=6 split a word into two three-bit field elements a,c and use its seven evaluations a+tc, t=0,…,6, in the field of eight elements. One cell per evaluation point and value gives 56 rows. Two different words agree at most once. Of the seven cells containing b, at most six are excluded by the forbidden words, so a suitable cell exists. Use this single row throughout the active sets at u. Every label is omitted by just seven of the 56 available rows, compared with the desired 32. The [direct check](../results/omission_rank_scalar.txt) uses arithmetic modulo z³+z+1 and verifies all the pair exclusions. No enumeration of 64^6 inputs is needed.

For general p≥2 this takes only O(p⁴) rows. Use a field of order q a power of two strictly above p(p−1), at most 2p(p−1). Read a word as the p binary coefficients of a polynomial of degree below p. Use all q evaluation points and q values. At most p(p−1) evaluations are forbidden for b since each nonzero difference has at most p−1 roots. Again the same row works throughout each fixed u. The construction also gives an exponential loss at fixed alphabet size 64 on products of the six-position example.

### What happens before elimination

Add one last position carrying another copy of the words. Its response is b. Each earlier position responds with the last input plus e_i. These are affine binary-vector functions, each independent of its own input. On the p-label sets hitting p different positions let h be the singleton given by the response of the unhit position. On all other sets of size at most p use h(S)=V−S. Then h is antitone, nonempty and avoids S. With C defined by complementation below k=p+1 and equal to V thereafter this is an actual assignment. Fixing the first p inputs and evaluating the last gives exactly g.

Instead fixing only the last position makes all remaining responses determined. Thus the one-position theorem gives the full count and an actual frequent label. For q₀=2^p and m=(p+1)q₀ the number of proper answers is

    ∑_{j=0}^p binom(m,j) − (p+1) q₀^p + m.

The replaced inputs are the transversals missing one position, and every singleton is available as a response. At p=6 the count is 10,525,309,693,585. In the relaxed list a row can depend even on input letters at inactive positions. Real values at identical inputs must agree and the omitted labels must meet the requirements from all their completions. The polynomial-size list does not give a small assignment or a counterexample to the model conjecture.

## Checks and open question

[Code](../results/omission_rank_scalar.py) · [Output](../results/omission_rank_scalar.txt). Run `python3 -B results/omission_rank_scalar.py` with Python 3.11 or later, assertions enabled. The exhaustive controls over moduli 2,3,4 use three, two and two positions respectively. They look for an agreeing extension by enumerating inputs and test all mixed maps (2). They independently find a question tree by recursion on input pools and check every pair of leaves. Every 17th table from index zero in lexicographic order also tests all local subsets for the charge. Larger samples use seed 1742250+100p+q for p positions and modulus q. The last 48 tests use seed 1742261 for the word version. These are ordinary proofs with finite controls.

**Open.** Can the answer count use the constraints from varying a single eliminated position away from its agreeing value? The vector example shows that using only the induced g is insufficient, even with monotonicity on each active cube.
