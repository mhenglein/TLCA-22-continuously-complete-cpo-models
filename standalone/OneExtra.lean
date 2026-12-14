import Repricing

/-! A missing label propagates a single unlisted value. We check the
set-theoretic step and the final numerical comparison separately.
The choice of representatives and the global budget are paper arguments. -/
namespace OneExtra
open PrivateFree IncidenceCost Repricing

variable {V : Type} [DecidableEq V] {C D : List V → V → Bool}
  {k : Nat} {i h : V} {Y U J : List V} {E : V → Bool}

/-- If D(J) contains h, every allowed extension K in U has actual
value E. Thus E already occurs at J and contains the pair images
for every member of U, provided J can still be extended by one. -/
theorem propagate (T : Table k C) (iu : (i :: U).length < k)
    (miss : C (i :: U) h = false)
    (trace : ∀ L, Index k Y L → ∀ x ∈ Y, D L x = true → x ∈ L)
    (mono : ∀ A L, Index k Y A → Index k Y L → A ⊆ L → ∀ x, D A x = true → D L x = true)
    (only : ∀ K, Index k Y K → K ⊆ U →
      C (i :: K) = E ∨ ∃ L, Index k Y L ∧ C (i :: K) = D L)
    (uy : U ⊆ Y) (ju : J ⊆ U) (idx : Index k Y J) (room : J.length + 3 < k)
    (hit : D J h = true) :
    C (i :: J) = E ∧ ∀ x ∈ U, ∀ y, C [i,x] y = true → E y = true := by
  have same (K : List V) (ix : Index k Y K) (sub : J ⊆ K) (ku : K ⊆ U) :
      C (i :: K) = E := by
    rcases only K ix ku with eq | ⟨L,il,eq⟩
    · exact eq
    have short : (i :: K).length < k := by
      have := ix.2.2.2
      simp only [List.length_cons]
      omega
    have jl : J ⊆ L := by
      intro x xj
      apply trace L il x (idx.1 xj)
      rw [← eq]
      exact T.ext _ short _ (List.mem_cons_of_mem _ (sub xj))
    have present := mono J L idx il jl h hit
    rw [← eq] at present
    have := T.mono _ _ (List.cons_subset_cons i ku) short iu h present
    simp [miss] at this
  refine ⟨same J idx (List.Subset.refl _) ju,?_⟩
  intro x xu y pair
  have extend : ∃ K, Index k Y K ∧ J ⊆ K ∧ K ⊆ U ∧ x ∈ K := by
    by_cases xj : x ∈ J
    · exact ⟨J,idx,List.Subset.refl _,ju,xj⟩
    have sub : x :: J ⊆ U := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact xu
      · exact ju hz
    exact ⟨x :: J,⟨sub.trans uy,List.nodup_cons.mpr ⟨xj,idx.2.1⟩,
      by have := idx.2.2.1; simp only [List.length_cons]; omega,room⟩,
      fun _ v => List.mem_cons_of_mem _ v, sub, List.mem_cons_self⟩
  obtain ⟨K,ix,jk,ku,xk⟩ := extend
  rw [← same K ix jk ku]
  have short : (i :: K).length < k := by
    have := ix.2.2.2
    simp only [List.length_cons]
    omega
  exact T.mono [i,x] _ (by simp [xk]) (by simp; omega) short y pair

omit [DecidableEq V] in
/-- At an exclusive pair (i,j), j cannot occur on any other pair
through i. The common absence of h gives a second missing label. -/
theorem outsidePair (T : Table k C) (rank : 2 < k)
    {x j : V} (xi : x ≠ i) (xj : x ≠ j) (xu : x ∈ U)
    (short : (i :: U).length < k) (miss : C (i :: U) h = false)
    (exclusive : Exclusive C i j) :
    C [i,x] h = false ∧ C [i,x] j = false := by
  constructor
  · cases e : C [i,x] h with
    | false => rfl
    | true =>
      have := T.mono [i,x] _ (by simp [xu]) rank short h e
      simp [miss] at this
  · cases e : C [i,x] j with
    | false => rfl
    | true =>
      have hit := T.mono [i,x] [x,i] (by simp) rank rank j e
      exact ((exclusive x i xi (T.ext [x,i] rank i (by simp)) hit).elim xi xj).elim

/-- At a projected maximum, either pay for the fourth smaller pair
or restore the half-discount. Other rows of the inner table are unchanged. -/
def innerRows (m r : Nat) :=
  let a := low m r
  let g := cap m r
  let u := partner m r 5
  let first := min (3*u+3*g) (4*u+2*g-a/2) + 23*a
  first :: (inside m r).drop 1

def projected (m r : Nat) :=
  let p := price m 2
  let c := price m 4
  let d := price m 5
  let base := r*endpoint m (m-(r-1)) + (if r = 7 then endpoint m (m-7) else 0)
  let inner := (innerRows m r).map (fun w => base+r*w)
  if r = 7 then inner else
    let fresh := if r = 8 then min (5*c+20*p) (min (6*c+20*p) (7*d+17*p))
                 else min (5*c+20*p) (6*c+18*p)
    (base+10*c+15*p+fresh) :: inner

/-- The lower bounds at the outer label. The two small covers share
the last alternative with three or more smaller incident values. -/
def rows (m : Nat) :=
  let p := price m 2
  let c := price m 4
  let d := price m 5
  let u := endpoint m (m-6)
  let t := endpoint m (m-7)
  let T := 15*c+35*p
  let seven := 7*u+T
  [6*d+T+7*p, 4*t+2*u+18*d+14*c+18*p,
   seven+3*c, seven+18*(d-c)+17*(c-p),
   seven+p+9*(d-p), seven+min (3*p) (2*p+8*(d-c)),
   8*u+T+min (2*p) (10*(d-p)), 5*u+3*t+T+p] ++
  (covers m).flatMap (projected m) ++
  (List.range (m-12)).map (fun x => large m (12+x))

def floorAt (m : Nat) := if 13 ≤ m ∧ m ≤ 19 then 110 else 111

def enough (m : Nat) :=
  (rows m).all (fun w => decide (floorAt m * scale < (2*m+1)*scale + m*w))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
theorem margins : ((List.range 25).map (9+·)).all enough = true := by decide

theorem count {m w n : Nat} (lo : 9 ≤ m) (hi : m ≤ 33) (cost : w ∈ rows m)
    (budget : (2*m+1)*scale + m*w ≤ n*scale) :
    111 ≤ n ∧ (n = 111 → 13 ≤ m ∧ m ≤ 19) := by
  have range : m ∈ (List.range 25).map (9+·) :=
    List.mem_map.mpr ⟨m-9,List.mem_range.mpr (by omega),by omega⟩
  have ok := List.all_eq_true.mp margins m range
  have strict : floorAt m * scale < (2*m+1)*scale + m*w :=
    of_decide_eq_true (List.all_eq_true.mp ok w cost)
  unfold floorAt at strict
  unfold scale at strict budget
  split at strict <;> omega

/-- An actual entry in the list fits 111. Removing the payment for
its one extra would fail to exceed 110. -/
theorem control :
    let p := price 15 2
    let w := 7*endpoint 15 9 + 15*price 15 4 + 35*p + p + 9*(price 15 5-p)
    let cost := 31*scale+15*w
    w ∈ rows 15 ∧ 88*cost = (110*88+7)*scale ∧ cost ≤ 111*scale ∧
      31*scale+15*(w-p) ≤ 110*scale := by
  decide

end OneExtra
