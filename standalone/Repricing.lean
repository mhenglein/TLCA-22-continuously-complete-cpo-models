import IncidenceCost

/-! Common omissions and a second use of the pair payment.
The cover selections and the sum over all labels remain paper arguments. -/
namespace Repricing
open PrivateFree IncidenceCost

variable {V : Type} [DecidableEq V] {C D : List V → V → Bool}
  {k : Nat} {i : V} {Y : List V}

/-- Adjoin i after removing one member. A nonfree set forces
an omission outside the set even after i has been added. -/
theorem outside (T : Table k C) (i : V) (len : Y.length + 1 = k)
    (bad : ¬ Free C Y) :
    ∃ z ∈ Y, ∃ h, h ∉ Y ∧ C (i :: Y.erase z) h = false := by
  have witness : ∃ z ∈ Y, C (Y.erase z) z = true := by
    apply Classical.byContradiction
    intro no
    apply bad
    intro z hz
    cases eq : C (Y.erase z) z with
    | false => rfl
    | true => exact (no ⟨z,hz,eq⟩).elim
  obtain ⟨z,hz,hit⟩ := witness
  have n := List.length_erase_of_mem hz
  have pos := List.length_pos_of_mem hz
  have short : (i :: Y.erase z).length < k := by
    simp only [List.length_cons]
    omega
  obtain ⟨h,miss⟩ := T.proper _ short
  refine ⟨z,hz,h,?_,miss⟩
  intro hy
  have found : C (i :: Y.erase z) h = true := by
    by_cases he : h = z
    · subst h
      exact T.mono _ _ (fun _ p => List.mem_cons_of_mem _ p) (by omega) short _ hit
    · exact T.ext _ short _ (List.mem_cons_of_mem _ ((List.mem_erase_of_ne he).mpr hy))
  simp [found] at miss

/-- Two partners that each cover the complement of Y force Y free. -/
theorem two (T : Table k C) (rank : 2 < k) (len : Y.length + 1 = k)
    {x y : V} (hx : x ∈ Y) (hy : y ∈ Y) (ne : x ≠ y)
    (left : ∀ h, h ∉ Y → C [i,x] h = true)
    (right : ∀ h, h ∉ Y → C [i,y] h = true) : Free C Y := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,hz,h,out,miss⟩ := outside T i len bad
  have n := List.length_erase_of_mem hz
  have pos := List.length_pos_of_mem hz
  have short : (i :: Y.erase z).length < k := by
    simp only [List.length_cons]
    omega
  have no (a : V) (ha : a ∈ Y) (hit : C [i,a] h = true) : a = z := by
    by_cases eq : a = z
    · exact eq
    have mem := (List.mem_erase_of_ne eq).mpr ha
    have sub : [i,a] ⊆ i :: Y.erase z := by simp [mem]
    have found := T.mono _ _ sub rank short h hit
    simp [found] at miss
  exact ne ((no x hx (left h out)).trans (no y hy (right h out)).symm)

/-- Indices for the list beyond singletons. -/
def Index (k : Nat) (Y J : List V) :=
  J ⊆ Y ∧ J.Nodup ∧ 2 ≤ J.length ∧ J.length + 2 < k

/-- The listed values D(J) agree with J on Y and respect inclusion.
The final premise says each actual choice i+J occurs on the list,
possibly at a different index. -/
theorem common (T : Table k C) (len : Y.length + 1 = k) (bad : ¬ Free C Y)
    (trace : ∀ L : List V, Index k Y L → ∀ x ∈ Y, D L x = true → x ∈ L)
    (mono : ∀ J L : List V, Index k Y J → Index k Y L → J ⊆ L → ∀ x, D J x = true → D L x = true)
    (listed : ∀ J : List V, Index k Y J →
      ∃ L : List V, Index k Y L ∧ C (i :: J) = D L) :
    ∃ z ∈ Y, ∃ h, h ∉ Y ∧ ∀ J : List V, J ⊆ Y.erase z → J.Nodup →
      2 ≤ J.length → J.length + 2 < k → D J h = false := by
  obtain ⟨z,hz,h,out,miss⟩ := outside T i len bad
  refine ⟨z,hz,h,out,?_⟩
  intro J hj nd lo hi
  have sub : J ⊆ Y := fun _ a => List.mem_of_mem_erase (hj a)
  have idx : Index k Y J := ⟨sub,nd,lo,hi⟩
  obtain ⟨L,hl,eq⟩ := listed J idx
  have js : (i :: J).length < k := by simp only [List.length_cons]; omega
  have smaller : J ⊆ L := by
    intro x hx
    apply trace L hl x (sub hx)
    rw [← eq]
    exact T.ext _ js _ (List.mem_cons_of_mem _ hx)
  have n := List.length_erase_of_mem hz
  have longer : (i :: Y.erase z).length < k := by
    simp only [List.length_cons]
    omega
  cases found : D J h with
  | false => rfl
  | true =>
    have hit := mono _ _ idx hl smaller _ found
    rw [← eq] at hit
    have full := T.mono _ _ (List.cons_subset_cons i hj) js longer h hit
    simp [full] at miss

/-- The unit is IncidenceCost.scale. A projected value missing j indices
can spend price m j over all its positions. -/
def low (m r : Nat) := price m 3 / (r-3)
def cap (m r : Nat) := price m 4 / (r-4)

def partner (m r j : Nat) :=
  let b := r-j
  min (price m j / b) ((price m j - low m r - (b-2)*cap m r) / 2)

/-- Check the reserve at every allowed pair size, including both ends
of the interval of sizes. -/
def validInner (m r : Nat) :=
  let a := low m r
  let c := cap m r
  decide (a ≤ c ∧ (r-3)*a = price m 3 ∧ (r-4)*c = price m 4 ∧
          2*partner m r 4+a = 2*c) &&
  (List.range (r-5)).all (fun t =>
    let j := 4+t
    let u := partner m r j
    decide (2*u + (r-j-2)*c + a ≤ price m j ∧ (r-j)*u ≤ price m j ∧
            (5 ≤ j → c ≤ u ∧ partner m r (j-1) ≤ u)))

/-- Selection in a rank-six assignment with no free five-set. -/
def inside (m r : Nat) : List Nat :=
  let a := low m r
  let c := cap m r
  let u := partner m r 5
  let t := partner m r 6
  let first := 3*u+3*c+23*a-a/2
  if r = 7 then [first,6*u+20*a] else
  [first, 2*u+3*t+10*a+10*min c (2*a),
   6*u+20*a+min (2*a) (min (a+5*(c-a)) (6*(c-a))),
   7*u+20*a, 7*t+17*a]

def liftCosts (m r : Nat) : List Nat :=
  let p := price m 2
  let c := price m 4
  let d := price m 5
  let u := endpoint m (m-6)
  let t := endpoint m (m-7)
  let base := r*endpoint m (m-(r-1)) + (if r = 7 then t else 0)
  let free := if r = 7 then 15*c+35*p+min p (min (4*(t-u)) (10*(d-p)))
              else 15*c+34*p+min p (c-p)
  (base+free) :: (inside m r).map (fun w => base+r*w)

def covers (m : Nat) := [7,8,9,10,11].filter (· < m)

/-- The maximum and six-colour rows and covers ≥ 12 are unchanged. -/
def localCosts (m : Nat) : List Nat :=
  let p := price m 2
  let c := price m 4
  let d := price m 5
  let u := endpoint m (m-6)
  let T := 15*c+35*p
  let seven := 7*u+T
  [6*d+T+7*p,
   4*endpoint m (m-7)+2*u+18*d+14*c+18*p,
   seven + 3*c,
   seven + 10*(d-p) + 4*(d-c),
   seven + p + 9*(d-p),
   seven + min (3*p) (2*p+8*(d-c)),
   8*u+T+min p (10*(d-p))] ++
  (covers m).flatMap (liftCosts m) ++
  (List.range (m-12)).map (fun x => large m (12+x))

/-- Outside 13 through 18, even a budget of 110 is too small. -/
def threshold (m : Nat) := if 13 ≤ m ∧ m ≤ 18 then 109 else 110

def safe (m : Nat) :=
  (covers m).all (validInner m) &&
  (localCosts m).all (fun w => decide (threshold m * scale < (2*m+1)*scale + m*w))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
theorem margins : ((List.range 25).map (9+·)).all safe = true := by decide

theorem count {m w n : Nat} (lo : 9 ≤ m) (hi : m ≤ 33) (cost : w ∈ localCosts m)
    (budget : (2*m+1)*scale + m*w ≤ n*scale) :
    110 ≤ n ∧ (n = 110 → 13 ≤ m ∧ m ≤ 18) := by
  have range : m ∈ (List.range 25).map (9+·) :=
    List.mem_map.mpr ⟨m-9,List.mem_range.mpr (by omega),by omega⟩
  have ok : safe m = true := List.all_eq_true.mp margins m range
  have h : threshold m * scale < (2*m+1)*scale + m*w :=
    of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 w cost)
  unfold scale at h budget
  unfold threshold at h
  split at h <;> omega

/-- The eight-cover row fits 110 at m=15. Discarding its improvement
would fail to clear 109 at that label count. -/
theorem control :
    let old := 8*endpoint 15 8 + 15*price 15 4 + 34*price 15 2
    let w := old + (price 15 4 - price 15 2)
    let cost := 31*scale+15*w
    w ∈ localCosts 15 ∧ 44*cost = (109*44+3)*scale ∧ cost ≤ 110*scale ∧
      31*scale+15*old ≤ 109*scale := by
  decide

end Repricing
