# Which one-label restrictions still obstruct carried maps?

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs

Let h be a rank-k assignment on V. Thus h(S) is a nonempty subset of V−S for |S|<k and decreases with S. Use V=h(∅), and write Q for the image. Its order is inclusion. For a label a put

    Q^a = {Y−a : a∈Y∈Q, Y≠{a}}.

A carrier on a poset assigns each vertex a nonempty set, increasing along the order. A carried map sends each flag to a chain on the carrier of its maximum. We use augmented simplicial chains over any field, with the identity in degree −1. The rank-j obstruction means that no such chain map vanishes in degree j−1. By the [trace argument](2026-12-14-omission-mesh.md#a-trace-obstruction-no-lattice-assumption) the original image has the rank-k obstruction with each row as its own carrier.

The rank-(k−1) obstruction can fail on every Q^a. Even allowing arbitrary carriers on any subposet can fail. A different operation replaces rows by their carriers and takes the full inclusion order of the new sets. This can add flags. With this allowance one can always obtain the rank-three obstruction from a rank-four assignment.

## Fixed carriers can fail at every k≥4

Take k disjoint pairs. At the empty input use V, at a singleton x use V−x, and at sizes 2 through k−2 return the union of the unhit pairs. At size k−1 give a singleton in an unhit pair. Arrange that both members of each pair occur as singletons. When just that pair is unhit, use which member of a fixed other pair was hit to choose the answer. These outputs are antitone and avoid the input. This fixes all singleton inputs on the extensive side and realizes all singleton and coatom rows.

For any a with mate b, every row in Q^a contains b except V−{a,b}. A selector using b wherever possible and one other label on that exceptional row uses only two labels. The induced simplicial chain map is zero in degree two and higher. Thus no Q^a has the desired obstruction. In Q each label still occurs in 2^(k−1)+2k−1 rows, counting the top, 2k−1 coatoms, the singleton and 2^(k−1)−2 proper unions of two or more pairs.

## Arbitrary carriers on the inherited order can fail at k=4

Take eight class names in two groups of four. Write s for cyclic successor within a group. For each pair ij of names use a set B_ij of output classes.

* Across groups use {s(i),s(j)}.
* Within a group use the entire opposite group and the members of {s(i),s(j)} outside {i,j}.

The sets avoid their endpoints. On each triple T the three pair sets have a common class. Use any opposite class for a triple in one group, or the successor of the isolated name for a two-one split. Moreover one pair set is contained in the union of the other two. In a single group take the pair opposite a name whose predecessor is outside the triple. For i,j in one group and k outside it choose i so s(i)≠j. Then B_ik⊆B_ij∪B_jk.

Make a distinct label w_T for each triple in a chosen common class, and a private marker for each pair ij and each c∈B_ij in class c. There are 152 labels. Let F_i be the complement of class i. Give Y_ij its private markers and all w_T with ij⊆T, so it meets exactly the classes B_ij.

On omissions of size at most three use the following responses according to the set of classes hit.

    ∅      V
    i      F_i
    i,j    Y_ij
    T      {w_T}       for three classes

Every row occurs. They avoid the input and the prescribed incidences give antitonicity. There are 93 rows. A marker lies in nine rows, a triple label in twelve. Both examples give actual increasing contractions by returning h(V−X) for |V−X|<k, and empty otherwise. Any |V|−k+1 lost labels would have nonempty output on their own, and the reset attains loss |V|−k.

Fix a label a and any subposet of the rows containing a. If the singleton is kept, a constant selector works because there is a least row. Otherwise the proper part has just F rows above Y rows. The F rows are incomparable, the Y rows are incomparable by their markers, and F rows meet seven classes whereas Y rows meet at most six. A Y_ij is below F_l precisely for l outside B_ij.

There is at most one Y row for a marker and at most three for a triple label. If all three occur, choose as center the Y whose B is contained in the union of the other two. Every F incident to at least two Y rows then contains the center. With one or two Y rows choose either as center, with the same conclusion.

For any monotone carriers choose a label in each Y's carrier, writing z for the choice at the center. At an F with two or more neighbors choose z, and with one neighbor use its choice. At an isolated F choose arbitrarily. Choose z at the top if present. Give a row with choice x the formal edge t_x=[z,x], with repeats zero, and send an oriented edge with choices x,y to t_y−t_x. This is carried. An edge to an F with one neighbor gives zero, and at every other edge maximum z is available. Boundaries agree since ∂t_x=x−z. The images telescope around every triangle, so set degree two and higher to zero. Without Y rows there is at most an antichain and a top, needing no triangles. This proves the claimed failure even when the carriers are freely chosen on a subposet with its original order.

## Allowing new comparabilities at rank four

For every rank-four assignment some Q^a contains a subposet with a monotone labeling by nonempty sets whose **image under inclusion** is the nonempty Boolean lattice on three names. This family has the rank-three obstruction, by the trace argument for the assignment taking complements on three names.

Take the inclusion-minimal distinct rows among the singleton-input values. They are incomparable with empty total intersection, since each singleton-input value contains a minimal one. If six of them share a label a, use the six incomparable rows in Q^a to realize all proper nonempty subsets of three names and the top for the whole set. This may create new comparabilities.

Otherwise choose six of these rows with empty intersection, allowing repetitions if there are fewer. For each chosen F_i fix a representative input label x_i giving it, using the same representative for repeats. Put

    Y_ij = h({x_i,x_j}),      C_ij = {l : Y_ij ⊆ F_l}.

Thus C_ij contains i,j. On a triple i,j,k the three C sets have union short of all six names. Otherwise the nonempty output on {x_i,x_j,x_k} would lie in all six F rows.

The lemma below gives a triple for which each intersection of two C sets has a member outside the third. Use these three distinct witnesses as column indices l. Among the three Y rows and the three F_l the incidence is exactly the six-cycle of the singletons and pairs on three names. Indeed every Y lies in two of the three columns and is missing from the third, forcing the three Y rows to be incomparable. No F_l can lie below a Y since the F_l are incomparable. All six rows contain any label a in the triple output and each has at least two labels, by the rank bound |h(S)|≥4−|S| obtained by adjoining the whole output. They and the top therefore already give the required subposet in Q^a, in this case without adding comparisons.

### Six-name lemma

Let C_ij contain i,j on each pair of six names, and suppose the three sets on each triple have union short of all six. Some triple has each pairwise intersection not contained in the third set.

Suppose otherwise. On every triple, some C set contains the opposite name, since that name belongs to the other two sets. Each C has size at most four, by adding any missing name to its endpoints. Some C has size four, since 15 sets of size at most three could cover only 15 of the 20 triples this way.

If the set at pair A misses exactly the two names of pair D, then C_D contains A. Indeed for x in A the triple consisting of x and D must cover an opposite name. Each pair from x to D misses the other member of D by applying the union condition to A and the first member. Thus C_D must contain x. It follows that the six names split into pairs A,B,D with

    C_A=A∪B,      C_B=B∪D,      C_D=D∪A.

Here C_B follows by applying the same rule to C_D. Use cyclic notation A,B,D and write x′ for the partner of x.

For x∈A and y∈B, C_xy misses x′ by applying the union condition to the triple x,y,y′. Also C_xy and C_xy′ are nested. Indeed their intersection contains x outside C_B, so one of their intersections with C_B must lie in the other set. Outside C_B both have only x.

No such cross set C_xy has size four. Otherwise its two missing names are x′ and one other. That other cannot be y′, since then C_(x′y′) would contain x by the two-missing-names rule. Thus write the other as z′ in D. Applying the rule around these new pairs gives

    C_xy misses x′,z′,
    C_(x′z′) misses y′,z,
    C_(y′z) misses x,y.

By nesting and maximal size, C_xy′⊆C_xy, C_y′z′⊆C_y′z and C_z′x⊆C_z′x′. The triple x,y′,z′ therefore has no opposite name covered. This contradiction proves the assertion.

Finally, the larger of the nested C_xy and C_xy′ contains x,y,y′ and has size at most three. Neither can contain a name of D. Cycling the same conclusion around the three groups gives no opposite name covered on any triple with one name in each group. This is the final contradiction.

**Open.** For k≥5 can some subfamily of some Q^a be monotonically relabeled onto the nonempty parts of the Boolean lattice on k−1 names? This would give 2^(k−1)−1 occurrences, and the omitted singleton supplies one more when it occurs. The preceding failures use the original order. They leave the absolute omission and model questions open.

## Checks

Run `python3 -B results/omission_rank_carriers.py` with Python 3.11 or later and assertions enabled. The [control](../results/omission_rank_carriers.py) ([output](../results/omission_rank_carriers.txt)) checks every short input at k=4,5,6 for the paired construction and the complete set of 93 hit-class patterns in the second construction. It checks all 488 nonempty choices of lower rows across label restrictions for the center condition with all incident F rows, sufficient for every subfamily of them. As a separate check of the six-name lemma it starts with one size-four set fixed by symmetry, then branches on the three possible intersection inclusions at a violating triple. Any counterexample extending the current sets would satisfy at least one of these inclusions, hence contain the corresponding enlarged set. The search rules out all branches in 11,100 distinct states. The proof above is independent of this check.
