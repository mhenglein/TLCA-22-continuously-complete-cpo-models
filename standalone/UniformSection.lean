import UniformTower

/-! Sections of the limit projections. To prove inequalities and relations,
propagate them down from the chosen coordinate, and up along its tail. -/
namespace Independent.Uniform
variable {r : Nat}

structure Point (G : Stage r) where
  get : (n : Nat) → El G n
  ok : ∀ n, dn G n (get (n+1)) = get n

variable {G : Stage r}

theorem Point.ext {a b : Point G} (h : ∀ i, a.get i = b.get i) : a = b := by
  cases a; cases b
  congr 1; exact funext h

instance : Pos (Point G) where
  le x y := ∀ i, x.get i ≤ y.get i
  refl _ _ := rr
  trans a b n := tr (a n) (b n)
  anti a b := Point.ext fun n => Pos.anti (a n) (b n)

theorem Point.step (x : Point G) (i : Nat) : up G i (x.get i) ≤ x.get (i+1) := by
  rw [← x.ok i]; exact cut G i _

private def back (G : Stage r) (k : Nat) : (n : Nat) → k ≤ n → El G n → El G k
  | 0, h, x => (show 0 = k by omega) ▸ x
  | n+1, h, x => if e : n+1 = k then e ▸ x else back G k n (by omega) (dn G n x)

private theorem atBack (k : Nat) (x : El G k) : back G k k (Nat.le_refl k) x = x := by
  cases k <;> simp [back]

private theorem prevBack (k n : Nat) (le : k+1 ≤ n) (x : El G n) :
    dn G k (back G (k+1) n le x) = back G k n (by omega) x := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases p : n = k
    · subst n
      rw [atBack,back,dite_eq_right (by omega),atBack]
    rw [back,back,dite_eq_right (by omega),dite_eq_right (by omega)]
    exact ih (by omega) _

private def atIndex (n : Nat) (x : El G n) : (k : Nat) → El G k
  | 0 => back G 0 n (Nat.zero_le _) x
  | k+1 => if h : k+1 ≤ n then back G (k+1) n h x else up G k (atIndex n x k)

private theorem atEarlier (n : Nat) (x : El G n) {k} (h : k ≤ n) :
    atIndex n x k = back G k n h x := by
  cases k
  · rfl
  · rw [atIndex,dite_eq_left h]

def embed (n : Nat) (x : El G n) : Point G where
  get := atIndex n x
  ok k := by
    by_cases h : k+1 ≤ n
    · rw [atEarlier n x h,atEarlier n x (show k ≤ n by omega),prevBack]
    rw [atIndex,dite_eq_right h,cancel]

theorem split (n : Nat) (x : El G n) : (embed n x).get n = x :=
  (atEarlier n x (Nat.le_refl _)).trans (atBack n x)

theorem tail (n : Nat) (x : El G n) {k} (le : n ≤ k) :
    (embed n x).get (k+1) = up G k ((embed n x).get k) := by
  change atIndex n x (k+1) = _
  rw [atIndex,dite_eq_right (by omega)]
  rfl

theorem above {P : Nat → Prop} {n} (base : P n)
    (next : ∀ k, n ≤ k → P k → P (k+1)) {k} (h : n ≤ k) : P k := by
  induction h with
  | refl => exact base
  | step h ih => exact next _ h ih

theorem across {P : Nat → Prop} {n} (base : P n)
    (prev : ∀ k, P (k+1) → P k) (next : ∀ k, n ≤ k → P k → P (k+1)) (k) : P k := by
  by_cases h : n ≤ k
  · exact above base next h
  suffices ∀ m, k ≤ m → P m → P k from this n (by omega) base
  intro m hm
  induction hm with
  | refl => exact id
  | step _ ih => exact fun e => ih (prev _ e)

theorem adj {n : Nat} {x : El G n} {y : Point G} :
    embed n x ≤ y ↔ x ≤ y.get n := by
  constructor
  · intro h; rw [← split n x]; exact h n
  intro h
  apply across (P := fun k => (embed n x).get k ≤ y.get k) (n := n)
  · rwa [split]
  · intro k a
    rw [← (embed n x).ok k,← y.ok k]
    exact (link G k).p.mono a
  intro k le a
  rw [tail n x le]
  exact tr ((link G k).e.mono a) (y.step _)

theorem embMono {n : Nat} {a b : El G n} (h : a ≤ b) : embed n a ≤ embed n b :=
  adj.mpr (by rwa [split])

theorem sameEmb {n} (x : El G n) : embed (n+1) (up G n x) = embed n x := by
  apply Pos.anti
  · apply adj.mpr
    rw [tail n x (Nat.le_refl _),split]
    exact rr
  apply adj.mpr
  rw [← (embed (n+1) _).ok n,split,cancel]
  exact rr

def approx (n : Nat) (x : Point G) := embed n (x.get n)

theorem sub (n) (x : Point G) : approx n x ≤ x := adj.mpr rr

theorem increases (n) (x : Point G) : approx n x ≤ approx (n+1) x := by
  unfold approx
  rw [← sameEmb (x.get n)]
  exact embMono (x.step n)

theorem recovers (x : Point G) : Lim (fun n => approx n x) x := by
  refine ⟨fun n => sub n x,fun _ h n => ?_⟩
  exact adj.mp (h n)

end Independent.Uniform
