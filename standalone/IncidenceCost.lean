import PrivateFree

/-! Sharing the cost of one omitted pair. Inputs are lists interpreted by
membership as in PrivateFree. The last comparison is conditional on the
selection of a lower bound at a label of at most average weight. -/
namespace IncidenceCost
open PrivateFree

variable {V : Type} {C : List V → V → Bool} {k : Nat} {x y a b : V}

/-- A position used by a generator which still permits one more label.
The output is required to contain everything except possibly x and y. -/
def Used (k : Nat) (C : List V → V → Bool) (x y a : V) :=
  ∃ s : List V, s.length + 1 < k ∧ a ∈ s ∧ ∀ z, z ≠ x → z ≠ y → C s z = true

/-- An endpoint of a pair covering the two omissions is unavailable. -/
theorem excluded (T : Table k C) (hx : C [a,b] x = true) (hy : C [a,b] y = true) :
    ¬ Used k C x y a := by
  rintro ⟨s,h,ha,rest⟩
  have h' : (b :: s).length < k := h
  have hs : s.length < k := by omega
  have hp : [a,b].length < k := by
    have := List.length_pos_of_mem ha
    simp only [List.length_cons, List.length_nil]
    omega
  have sub : [a,b] ⊆ b :: s := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact List.mem_cons_of_mem _ ha
    · exact List.mem_cons_self
  obtain ⟨z,hz⟩ := T.proper _ h'
  have no (u : V) (hu : C [a,b] u = true) : z ≠ u := by
    rintro rfl
    have := T.mono _ _ sub hp h' _ hu
    simp [hz] at this
  have hit := T.mono s (b :: s) (fun _ v => List.mem_cons_of_mem _ v)
    hs h' z (rest z (no x hx) (no y hy))
  simp [hz] at hit

/-- Every pair covering x,y starts in {x,y}. The quantifier includes
the opposite orientation, by monotonicity on lists with the same members. -/
def Exclusive (C : List V → V → Bool) (x y : V) :=
  ∀ a b, a ≠ b → C [a,b] x = true → C [a,b] y = true → a = x ∨ a = y

theorem saturated (T : Table k C)
    (full : ∀ a, a ≠ x → a ≠ y → Used k C x y a) : Exclusive C x y := by
  intro a b _ hx hy
  by_cases h : a = x
  · exact .inl h
  exact .inr (Classical.byContradiction fun h' => excluded T hx hy (full a h h'))

/-- One exclusive pair leaves only its own two incident positions on its
value. This also gives injectivity on unordered exclusive pairs. -/
theorem endpoints (T : Table k C) (rank : 2 < k) (only : Exclusive C x y)
    (ne : a ≠ b) (eq : C [a,b] = C [x,y]) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have hx : C [a,b] x = true := eq.symm ▸ T.ext [x,y] rank x (by simp)
  have hy : C [a,b] y = true := eq.symm ▸ T.ext [x,y] rank y (by simp)
  have sub : [a,b] ⊆ [b,a] := by simp
  have h := only a b ne hx hy
  have h' := only b a ne.symm (T.mono _ _ sub rank rank _ hx) (T.mono _ _ sub rank rank _ hy)
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl
  · contradiction
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩
  · contradiction

/-- The identity on seven labels really uses every position outside a pair. -/
def identityRow (s : List (Fin 7)) (x : Fin 7) := decide (x ∈ s)

theorem identityTable : Table 7 identityRow := by
  constructor
  · intro s _ a ha
    exact decide_eq_true ha
  · intro s t sub _ _ a h
    exact decide_eq_true (sub (of_decide_eq_true h))
  · intro s hs
    apply Classical.byContradiction
    intro bad
    have sub : List.finRange 7 ⊆ s := by
      intro a _
      by_cases h : a ∈ s
      · exact h
      exact False.elim (bad ⟨a,decide_eq_false h⟩)
    have len := (List.nodup_finRange 7).length_le_of_subset sub
    simp only [List.length_finRange] at len
    omega

theorem tight :
    (∀ a, a ≠ 0 → a ≠ 1 → Used 7 identityRow 0 1 a) ∧
    ¬ Used 7 identityRow 0 1 0 := by
  have all : ∀ a : Fin 7, a ≠ 0 → a ≠ 1 → a ∈ [2,3,4,5,6] := by decide
  constructor
  · intro a ha hb
    exact ⟨[2,3,4,5,6], by decide, all a ha hb,
      fun z hx hy => decide_eq_true (all z hx hy)⟩
  · exact excluded (a := 0) (b := 1) identityTable (by decide) (by decide)

/-- Twice lcm(1,…,31) times lcm(1,…,9), for exact prices. -/
def scale : Nat := 363896953291872000

def price (m j : Nat) := scale / (m - min 5 (max 3 j))

/-- Lower price per endpoint, with a reserve for an exclusive pair. -/
def endpoint (m b : Nat) :=
  min (scale / b) ((scale - price m 2 - (b-2)*price m 5) / 2)

/-- The reserve fits even if all other positions are charged the cap.
Check the largest discount and monotonicity of the lower price too. -/
def valid (m : Nat) :=
  let p := price m 2
  let d := price m 5
  decide ((m-3)*p = scale ∧ (m-5)*d = scale ∧ (m-4)*price m 4 = scale ∧
          2*endpoint m (m-5) + p = 2*d ∧ d ≤ 2*p) &&
  (List.range (m-6)).all (fun t =>
    let b := t+2
    let u := endpoint m b
    decide (p + 2*u + (b-2)*d ≤ scale ∧ b*u ≤ scale ∧
            (b < m-5 → d ≤ u ∧ endpoint m (b+1) ≤ u)))

def inner (m r j : Nat) :=
  (price m j - (if r = 9 then price m 2 else 0)) / (r-j)

/-- Nonnegative expansions of the projected rank-six estimates. -/
def six (m r : Nat) : List Nat :=
  let a := inner m r 2
  let b := inner m r 3
  let c := inner m r 4
  let d := inner m r 5
  let e := inner m r 6
  let largest := 3*d + 3*c + 12*b + 11*a
  if r = 7 then [largest, 6*d + 10*b + 10*a] else
  [largest,
   2*d + 3*e + b + 6*min c (2*b) + 3*min d (2*b) + 3*a + 6*min b (2*a) + min c (2*a),
   6*d + 10*b + 12*a,
   6*d + 5*c + 5*b + 11*a,
   6*d + 6*c + 4*b + 10*a,
   7*d + 10*b + 10*a,
   7*e + 8*b + 9*a]

def lifted (m r : Nat) : List Nat :=
  let p := price m 2
  let base := r*endpoint m (m-(r-1)) + (if r = 7 then endpoint m (m-7) else 0)
  let free := base + 15*price m 4 + (if r = 7 then 35 else 34)*p
  let separate := if r = 9 then 45*p else 0
  free :: (six m r).map (fun w => base + separate + r*w)

def large (m r : Nat) := r*endpoint m (m-(r-1)) + (62-2*r)*price m 2

def costs (m : Nat) : List Nat :=
  let p := price m 2
  let c := price m 4
  let d := price m 5
  let u := endpoint m (m-6)
  [6*d + 15*c + 42*p,
   4*endpoint m (m-7) + 2*u + 18*d + 14*c + 18*p,
   7*u + 15*c + 37*p,
   7*u + 9*d + 15*c + 26*p,
   8*u + 15*c + 35*p] ++
  ([7,8,9,10,11].filter (· < m)).flatMap (lifted m) ++
  (List.range (m-12)).map (fun x => large m (12+x))

def passes (m : Nat) :=
  valid m && (costs m).all (fun w => decide (108*scale < (2*m+1)*scale + m*w))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
theorem margins : ((List.range 25).map (9+·)).all passes = true := by decide

theorem checked {m : Nat} (lo : 9 ≤ m) (hi : m ≤ 33) :
    valid m = true ∧ ∀ w ∈ costs m, 108*scale < (2*m+1)*scale + m*w := by
  have range : m ∈ (List.range 25).map (9+·) :=
    List.mem_map.mpr ⟨m-9,List.mem_range.mpr (by omega),by omega⟩
  have h := Bool.and_eq_true_iff.mp (show passes m = true from List.all_eq_true.mp margins m range)
  exact ⟨h.1,fun w hw => of_decide_eq_true (List.all_eq_true.mp h.2 w hw)⟩

theorem count {m w n : Nat} (lo : 9 ≤ m) (hi : m ≤ 33) (cost : w ∈ costs m)
    (budget : (2*m+1)*scale + m*w ≤ n*scale) : 109 ≤ n := by
  have h := (checked lo hi).2 w cost
  unfold scale at h budget
  omega

/-- At 14 labels the six-cover price clears 108 by 4/33 and fits 109.
Full price on an exclusive pair of size nine would overspend. -/
theorem control :
    let w := 8*endpoint 14 8 + 15*price 14 4 + 35*price 14 2
    let total := 29*scale + 14*w
    w ∈ costs 14 ∧ 33*total = (108*33+4)*scale ∧ total ≤ 109*scale ∧
      scale < 9*price 14 5 + price 14 2 := by
  decide

end IncidenceCost
