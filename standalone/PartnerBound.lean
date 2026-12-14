import Std

/-! Partner colours at rank six. The tournament facts are general.
The final count takes the combinatorial selection as an explicit hypothesis. -/
namespace PartnerBound

variable {A : Type} {win : A → A → Prop}

/-- The vertex defeats at most one opponent. -/
def Low (win : A → A → Prop) (x : A) :=
  ∀ y z, win x y → win x z → y = z

/-- Among four distinct vertices, one defeats at least two others.
In particular at most three vertices can have a unique win. -/
theorem four (play : ∀ x y, x ≠ y → win x y ∨ win y x)
    {a b c d : A} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (la : Low win a) (lb : Low win b) (lc : Low win c) (ld : Low win d) :
    False := by
  have steps (x y z : A) (xz : x ≠ z) (yz : y ≠ z) (xy : x ≠ y)
      (lx : Low win x) (lz : Low win z) (h : win x y) : win y z := by
    have zx := (play x z xz).resolve_left (fun v => yz (lx y z h v))
    exact (play y z yz).resolve_right (fun v => xy (lz x y zx v))
  rcases play a b ab with h | h
  · exact cd (lb c d (steps a b c ac bc ab la lc h) (steps a b d ad bd ab la ld h))
  · exact cd (la c d (steps b a c bc ac ab.symm lb lc h)
      (steps b a d bd ad ab.symm lb ld h))

/-- In the ungrouped case on seven retained labels, q counts pair
outputs, n counts pair or triple outputs, z sums 5 minus support size. -/
theorem seven {q n z : Nat} (pairs : 21 + q ≤ 2*z)
    (ends : 28 ≤ q+z) (inc : 70+z ≤ 5*n) (few : 28 ≤ 3*q) :
    18 ≤ n ∧ 10 ≤ q ∧ (q = 10 → 10 < z) := by omega

/-- The previous inequalities alone still permit seventeen outputs.
The second example tests the low pair count at eighteen. -/
theorem controls :
    (28 ≤ 13+15 ∧ 70+15 ≤ 5*17 ∧ 28 ≤ 3*13 ∧ ¬21+13 ≤ 2*15) ∧
    (21+10 ≤ 2*18 ∧ 28 ≤ 10+18 ∧ 70+18 ≤ 5*18 ∧ 28 ≤ 3*10) := by decide

/-- A common denominator for the costs. -/
def scale : Nat := 360360

/-- Counts with size caps m−7 through m−2, in that order. -/
def row (m a b c d e f : Nat) :=
  a*(scale/(m-7)) + b*(scale/(m-6)) + c*(scale/(m-5)) +
  d*(scale/(m-4)) + e*(scale/(m-3)) + f*(scale/(m-2))

def costs (m : Nat) :=
  [row m 0 0 3 3 12 11, row m 0 3 5 7 7 3,
   row m 0 0 6 0 10 12, row m 0 0 6 5 5 11, row m 0 3 3 9 1 10,
   row m 0 0 7 1 9 10, row m 0 7 0 0 11 7, row m 8 0 0 0 8 8]

theorem exactDiv {r : Nat} (lo : 2 ≤ r) (hi : r ≤ 12) :
    scale / r * r = scale := by
  have cases : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨
      r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem margin {m w : Nat} (lo : 9 ≤ m) (hi : m ≤ 14) (h : w ∈ costs m) :
    62 * scale < (2*m+1)*scale + m*w := by
  have cases : m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 := by omega
  have all : (costs m).all (fun c => decide (62 * scale < (2*m+1)*scale + m*c)) = true := by
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp all w h)

/-- One of the listed costs per label and the upper bound on their sum
are the premises established by the counting argument on paper. -/
theorem count {m n : Nat} {ws : List Nat}
    (lo : 9 ≤ m) (hi : m ≤ 14) (size : ws.length = m)
    (localCost : ∀ w ∈ ws, w ∈ costs m) (budget : ws.sum ≤ n*scale) :
    63 ≤ 2*m + 1 + n := by
  have someCost : ∃ c ∈ ws, ws.sum ≥ m*c := by
    have pick (xs : List Nat) (ne : xs ≠ []) : ∃ c ∈ xs, xs.sum ≥ xs.length*c := by
      induction xs with
      | nil => contradiction
      | cons a xs ih =>
        by_cases h : xs = []
        · subst xs
          exact ⟨a, by simp, by simp⟩
        obtain ⟨c,hc,le⟩ := ih h
        rw [List.length_cons, List.sum_cons]
        by_cases ac : a ≤ c
        · refine ⟨a, by simp, ?_⟩
          have := Nat.mul_le_mul_left xs.length ac
          rw [Nat.add_mul, Nat.one_mul]
          omega
        · refine ⟨c, List.mem_cons_of_mem _ hc, ?_⟩
          rw [Nat.add_mul, Nat.one_mul]
          omega
    rw [← size]
    exact pick ws (by intro h; simp [h] at size; omega)
  obtain ⟨c,hc,le⟩ := someCost
  have h := margin lo hi (localCost c hc)
  unfold scale at h budget
  omega

end PartnerBound
