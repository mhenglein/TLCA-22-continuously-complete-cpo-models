import Std

/-! Finite counts for the loss of information in a monotone contraction.
Lists of outcomes may contain repetitions. The two copies share the
exposed bits and range independently over the remaining sample list. -/
namespace EntropyLoss
open Classical
noncomputable section

variable {A B C : Type}

def total (l : List A) (f : A → Nat) : Nat := (l.map f).sum

theorem bound {f g : A → Nat} (l : List A) (h : ∀ x, f x ≤ g x) :
    total l f ≤ total l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x l ih => exact Nat.add_le_add (h x) ih

theorem factor (l : List A) (a : Nat) (f : A → Nat) :
    total l (fun x => a * f x) = a * total l f := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp [total, Nat.mul_add] at ih ⊢; exact ih

theorem constSum (l : List A) (a : Nat) :
    total l (fun _ => a) = l.length * a := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    change a + total l (fun _ => a) = (l.length + 1) * a
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem addSum (l : List A) (f g : A → Nat) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change f x + g x + total l _ = (f x + total l f) + (g x + total l g)
    rw [ih]
    omega

theorem swap (l : List A) (s : List B) (f : A → B → Nat) :
    total l (fun x => total s (f x)) =
    total s (fun y => total l (fun x => f x y)) := by
  induction l with
  | nil =>
    change 0 = total s (fun _ => 0)
    rw [constSum, Nat.mul_zero]
  | cons x l ih =>
    change total s (f x) + total l _ =
      total s (fun y => f x y + total l (fun z => f z y))
    rw [addSum, ih]

abbrev Row (A : Type) := A → Prop
abbrev Map (A : Type) := Row A → Row A
def bit (p : Prop) : Nat := if p then 1 else 0
def size (l : List A) (s : Row A) : Nat := total l (fun x => bit (s x))
def force (i : A) (s : Row A) : Row A := fun j => j = i ∨ s j
def join (s t : Row A) : Row A := fun j => s j ∨ t j
def fails (H : Map A) (i : A) (s : Row A) := ¬H (force i s) i
def inc (H : Map A) :=
  ∀ s t, (∀ j, s j → t j) → ∀ j, H s j → H t j
def contract (H : Map A) := ∀ s j, H s j → s j
def lost (H : Map A) (s : Row A) : Row A := fun i => s i ∧ ¬H s i

variable {H : Map A}

theorem lossBound (l : List A) (d : Nat) (h : inc H) (c : contract H)
    (e : ∀ s, (∀ i, ¬ H s i) → size l s ≤ d) (s : Row A) :
    size l (lost H s) ≤ d := by
  apply e
  intro i u
  exact (c _ _ u).2 (h _ s (fun _ z => z.1) i u)

theorem down (h : inc H) (i : A) (s t : Row A)
    (f : fails H i (join s t)) : fails H i s ∧ fails H i t := by
  constructor
  · exact fun e => f (h _ _ (fun _ => Or.imp id Or.inl) i e)
  · exact fun e => f (h _ _ (fun _ => Or.imp id Or.inr) i e)

theorem event (H : Map A) (i : A) (s : Row A) :
    (s i ∧ fails H i s) ↔ lost H s i := by
  by_cases a : s i
  · have eq : force i s = s := by
      apply funext
      intro j
      exact propext ⟨fun h => h.elim (fun e => e.symm ▸ a) id, Or.inr⟩
    simp [fails, lost, eq]
  · simp [lost, a]

def single (H : Map A) (i : A) (l : List C) (x : C → Row A) :=
  total l (fun z => bit (fails H i (x z)))

def pairs (H : Map A) (i : A) (l : List C) (x : C → Row A) :=
  total l fun z => total l fun y => bit (fails H i (join (x z) (x y)))

theorem square (h : inc H) (i : A) (l : List C) (x : C → Row A) :
    pairs H i l x ≤ single H i l x * single H i l x := by
  let f := fun z => bit (fails H i (x z))
  calc
    _ ≤ total l (fun z => total l (fun y => f z * f y)) := by
      apply bound
      intro z
      apply bound
      intro y
      by_cases w : fails H i (join (x z) (x y))
      · have v := down h i _ _ w
        simp [f, bit, w, v.1, v.2]
      · simp [bit, w]
    _ = total l f * total l f := by
      simp only [factor]
      conv => lhs; arg 2; ext; rw [Nat.mul_comm]
      rw [factor]
    _ = _ := rfl

/-- X is the common one-copy input with prefix index w and suffix index z.
The ratio a/b gives the chance of any given bit in the mixed sample,
independently of any test on all the other bits. -/
def Balanced (W : List B) (L : List C) (X : B → C → Row A) (a b : Nat) :=
  ∀ i (P : Row A → Prop),
    a * total W (fun w => total L (fun z => bit (P (force i (X w z))))) =
    b * total W (fun w => total L (fun z =>
      bit (X w z i ∧ P (force i (X w z)))))

variable {W : List B} {L : List C} {X : B → C → Row A} {a b : Nat}

theorem average (labels : List A) (d : Nat) (bal : Balanced W L X a b)
    (loss : ∀ s, size labels (lost H s) ≤ d) :
    a * total labels (fun i => total W (fun w => single H i L (X w))) ≤
    b * (W.length * (L.length * d)) := by
  let g := fun i w z => bit (lost H (X w z) i)
  have one (i : A) :
      a * total W (fun w => single H i L (X w)) =
      b * total W (fun w => total L (g i w)) := by
    have h := bal i (fun u => ¬H u i)
    have eq (w : B) (z : C) :
        bit (X w z i ∧ ¬H (force i (X w z)) i) = g i w z :=
      congrArg bit (propext (event H i (X w z)))
    simp only [eq] at h
    exact h
  calc
    _ = b * total labels (fun i => total W (fun w => total L (g i w))) := by
      rw [← factor, ← factor labels b]
      simp only [one]
    _ = b * total W (fun w => total L (fun z => size labels (lost H (X w z)))) := by
      rw [swap labels W (fun i w => total L (g i w))]
      simp only [swap labels L (fun i z => g i _ z)]
      rfl
    _ ≤ b * total W (fun _ => total L (fun _ => d)) := by
      apply Nat.mul_le_mul_left
      exact bound W (fun w => bound L (fun z => loss _))
    _ = _ := by simp only [constSum]

theorem localCost (h : inc H) (i : A) (l : List C) (x : C → Row A)
    (u n : Nat) (sq : u*u ≤ n*n*pairs H i l x) :
    u ≤ n * single H i l x := by
  by_cases enough : u ≤ n * single H i l x
  · exact enough
  have lo := Nat.lt_of_not_ge enough
  have lt := Nat.mul_lt_mul_of_lt_of_lt lo lo
  rw [Nat.mul_mul_mul_comm n _ n _] at lt
  exact False.elim (Nat.not_lt_of_le
    (Nat.le_trans sq (Nat.mul_le_mul_left (n*n) (square h i l x))) lt)

/-- Scale each cost by n times the length of the suffix list.
Its normalized square is bounded by the two-copy loss probability.
The summed cost, averaged over prefixes, is at most d/(a/b). -/
theorem aggregate (labels : List A) (d n : Nat) (cost : A → B → Nat)
    (h : inc H) (c : contract H)
    (e : ∀ s, (∀ i, ¬ H s i) → size labels s ≤ d)
    (bal : Balanced W L X a b)
    (sq : ∀ i w, cost i w * cost i w ≤ n*n*pairs H i L (X w)) :
    a * total labels (fun i => total W (cost i)) ≤
      n * (b * (W.length * (L.length * d))) := by
  calc
    _ ≤ a * total labels (fun i => total W (fun w => n * single H i L (X w))) := by
      exact Nat.mul_le_mul_left _ (bound labels fun i =>
        bound W fun w => localCost h i L (X w) _ _ (sq i w))
    _ = n * (a * total labels (fun i => total W (fun w => single H i L (X w)))) := by
      simp only [factor]
      rw [Nat.mul_left_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (average labels d bal (lossBound labels d h c e))

end
end EntropyLoss
