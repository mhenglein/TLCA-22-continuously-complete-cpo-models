import Std

/-! Five-bit masks, with the table extended by top on inputs of size ≥ 4. -/
namespace TraceBound

def row (s : Nat) : Nat :=
  [0,1,2,3,4,5,14,15,8,25,11,27,12,29,15,31,
   16,21,18,23,22,23,30,31,24,29,27,31,30,31,31,31][s]?.getD 31

def wt (s : Nat) := s%2 + s/2%2 + s/4%2 + s/8%2 + s/16%2
def masks := List.range 32

theorem valid : masks.all (fun s =>
    (s &&& row s == s) && ((row s == 31) == (wt s ≥ 4 : Bool)) &&
    masks.all fun t => (s &&& t != s) || (row s &&& row t == row s)) = true := by
  decide +kernel

theorem obstruction : masks.all (fun b => (wt b != 4) ||
    masks.any fun a => (a &&& b == a) &&
      masks.all fun s => (row s &&& b != a)) = true := by
  decide +kernel

theorem split : masks.all (fun b => (wt b != 3) ||
    masks.all fun a => (a &&& b != a) ||
      ((masks.map row).eraseDups.filter (fun x => x &&& b == a)).length ≥ 2) = true := by
  decide +kernel

/-- Two distinct outputs per trace suffice. The separating coordinate can vary. -/
theorem count {X Y : Type} [DecidableEq X] (f : X → Y) (xs : List X)
    (ys : List Y) (nd : ys.Nodup)
    (h : ∀ y ∈ ys, ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ f a = y ∧ f b = y) :
    2 * ys.length ≤ xs.length := by
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨a,ha,b,hb,ne,fa,fb⟩ := h y (by simp)
    have hb' := List.mem_erase_of_ne (Ne.symm ne) |>.mpr hb
    have small := ih ((xs.erase a).erase b) (List.nodup_cons.mp nd).2 (by
      intro z hz
      obtain ⟨c,hc,d,hd,cd,fc,fd⟩ := h z (by simp [hz])
      have keep : ∀ x ∈ xs, f x = z → x ∈ (xs.erase a).erase b := by
        intro x hx fx
        have zy : z ≠ y := by
          rintro rfl
          exact (List.nodup_cons.mp nd).1 hz
        rw [List.mem_erase_of_ne (show x ≠ b by rintro rfl; exact zy (fx.symm.trans fb)),
            List.mem_erase_of_ne (show x ≠ a by rintro rfl; exact zy (fx.symm.trans fa))]
        exact hx
      exact ⟨c,keep c hc fc,d,keep d hd fd,cd,fc,fd⟩)
    rw [List.length_erase_of_mem hb', List.length_erase_of_mem ha] at small
    have pos := List.length_pos_of_mem hb'
    rw [List.length_erase_of_mem ha] at pos
    simp only [List.length_cons]
    omega

#print axioms valid
#print axioms obstruction
#print axioms split
#print axioms count
end TraceBound

namespace TraceBound
/-- Query a label, then recurse separately on each answer. -/
def tree {X I : Type} (bit : I → X → Bool) : Nat → List X → Prop
  | 0, xs => xs ≠ []
  | n+1, xs => ∃ i, tree bit n (xs.filter (bit i)) ∧
                    tree bit n (xs.filter (fun x => !(bit i x)))

theorem treeCount {X I : Type} (bit : I → X → Bool) (n : Nat) (xs : List X)
    (h : tree bit n xs) : 2^n ≤ xs.length := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => exact False.elim (h rfl)
    | cons => simp
  | succ n ih =>
    obtain ⟨i,l,r⟩ := h
    have hl := ih _ l
    have hr := ih _ r
    have eq : (xs.filter (bit i)).length +
        (xs.filter (fun x => !(bit i x))).length = xs.length := by
      clear hl hr l r
      induction xs with
      | nil => rfl
      | cons a xs hi =>
        cases e : bit i a <;> simp [e] <;> omega
    rw [Nat.pow_succ]
    omega

#print axioms treeCount
end TraceBound
