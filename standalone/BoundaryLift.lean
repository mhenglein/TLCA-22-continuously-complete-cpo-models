import Std

/-! Changing a proper assignment near separated sets. Rows are predicates.
In the finite application L lists every label once. The counting arguments
also work with multiplicities, except where a deletion is counted. -/
namespace BoundaryLift
open Classical
noncomputable section
variable {A I : Type}

abbrev Row (A : Type) := A → Prop
def Sub (s u : Row A) := ∀ x, s x → u x
def count (L : List A) (s : Row A) := (L.filter fun x => decide (s x)).length

theorem mono (L : List A) {s u : Row A} (h : Sub s u) :
    count L s ≤ count L u := by
  induction L with
  | nil => simp [count]
  | cons x L ih =>
    have w := h x
    by_cases a : s x <;> by_cases b : u x <;>
      simp [count,a,b] at w ih ⊢ <;> omega

theorem union (L : List A) (s u : Row A) :
    count L (fun x => s x ∨ u x) + count L (fun x => s x ∧ u x) =
    count L s + count L u := by
  induction L with
  | nil => simp [count]
  | cons x L ih =>
    by_cases a : s x <;> by_cases b : u x <;>
      simp [count,a,b] at ih ⊢ <;> omega

theorem disjoint (L : List A) {s u v : Row A}
    (h : Sub s v) (j : Sub u v) (e : ∀ x, s x → ¬u x) :
    count L s + count L u ≤ count L v := by
  have w := mono L (s := fun x => s x ∨ u x) (u := v)
    (fun x => Or.rec (h x) (j x))
  have z : count L (fun x => s x ∧ u x) = 0 := by
    have no : ∀ x, ¬(s x ∧ u x) := fun x y => e x y.1 y.2
    simp [count, no]
  have := union L s u
  omega

/-- W is a witness. Its two distinguished subsets U trigger insertions
of the complements of M. -/
structure Site (A : Type) where
  W : Row A
  U : Bool → Row A
  M : Bool → Row A

structure Valid (L : List A) (k a t : Nat) (w : Site A) : Prop where
  inside : ∀ b, Sub (w.U b) w.W
  cover : ∀ x, w.W x → w.U false x ∨ w.U true x
  apart : ∀ b x, w.W x → ¬w.M b x
  large : ∀ b, a < count L (w.U b)
  close : ∀ b, k ≤ count L (w.U b) + t + 1
  one : ∀ b, count L (w.U b) + count L (w.M b) = k
  both : count L w.W + count L (fun x => w.M false x ∧ w.M true x) = k

structure Data (A I : Type) where
  L : List A
  k : Nat
  a : Nat
  t : Nat
  site : I → Site A
  G : Row A → Row A
  valid : ∀ i, Valid L k a t (site i)
  sep : ∀ i j, i ≠ j → count L (fun x => (site i).W x ∧ (site j).W x) + 2*t ≤ a
  fill : ∀ i s, count L s < k → Sub (site i).W (G s)
  ext : ∀ s, count L s < k → Sub s (G s)
  inc : ∀ s u, count L u < k → Sub s u → Sub (G s) (G u)
  miss : ∀ s, count L s < k → ¬∀ x, G s x

variable (d : Data A I) {s u : Row A} {i j : I}

def near (s : Row A) (i : I) :=
  count d.L (fun x => s x ∧ ¬ (d.site i).W x) ≤ d.t

def insertAt (w : Site A) (s : Row A) (x : A) :=
  ∃ b, Sub (w.U b) s ∧ ¬w.M b x

def out (s : Row A) (x : A) :=
  s x ∨ d.a < count d.L s ∧
    (((∀ i, ¬ near d s i) ∧ d.G s x) ∨
      ∃ i, near d s i ∧ ((d.site i).W x ∨ insertAt (d.site i) s x))

theorem extensive (s : Row A) : Sub s (out d s) := fun _ => .inl

theorem fixed (h : count d.L s ≤ d.a) (x : A) : out d s x ↔ s x :=
  ⟨fun v => v.elim id (fun y => False.elim (Nat.not_lt_of_le h y.1)), Or.inl⟩

theorem shrink (e : Sub s u) (n : near d u i) : near d s i :=
  Nat.le_trans (mono d.L (fun x h => ⟨e x h.1, h.2⟩)) n

theorem unique (h : d.a < count d.L s) (p : near d s i) (q : near d s j) :
    i = j := by
  apply Classical.byContradiction
  intro ne
  let c := fun x => (d.site i).W x ∧ (d.site j).W x
  let r := fun x => s x ∧ ¬ (d.site i).W x
  let v := fun x => s x ∧ ¬ (d.site j).W x
  have cover : Sub s (fun x => c x ∨ r x ∨ v x) := by
    intro x sx
    by_cases a : (d.site i).W x
    · by_cases b : (d.site j).W x
      · exact .inl ⟨a,b⟩
      · exact .inr (.inr ⟨sx,b⟩)
    · exact .inr (.inl ⟨sx,a⟩)
  have m := mono d.L cover
  have a := union d.L c (fun x => r x ∨ v x)
  have b := union d.L r v
  have f := d.sep i j ne
  unfold near at p q
  unfold c r v at m a b
  omega

theorem trigger {b : Bool} (h : count d.L s < d.k)
    (f : Sub ((d.site i).U b) s) : d.a < count d.L s ∧ near d s i := by
  have v := d.valid i
  refine ⟨Nat.lt_of_lt_of_le (v.large b) (mono d.L f), ?_⟩
  have a := disjoint d.L (u := fun x => s x ∧ ¬ (d.site i).W x)
    f (fun _ hx => hx.1) (fun x e z => z.2 (v.inside b x e))
  have := v.close b
  unfold near
  omega

theorem far (l : d.a < count d.L s) (h : count d.L s < d.k)
    (f : ∀ i, ¬ near d s i) (x : A) : out d s x ↔ d.G s x := by
  constructor
  · rintro (e | ⟨_, (⟨_,e⟩ | ⟨i,n,_⟩)⟩)
    · exact d.ext s h x e
    · exact e
    · exact False.elim (f i n)
  · exact fun e => .inr ⟨l, .inl ⟨f,e⟩⟩

theorem localRule (l : d.a < count d.L s) (n : near d s i) (x : A) :
    out d s x ↔ s x ∨ (d.site i).W x ∨ insertAt (d.site i) s x := by
  constructor
  · rintro (e | ⟨_, (⟨f,_⟩ | ⟨j,p,e⟩)⟩)
    · exact .inl e
    · exact False.elim (f i n)
    · rw [unique d l n p]
      exact .inr e
  · exact Or.imp id (fun e => ⟨l, .inr ⟨i,n,e⟩⟩)

theorem increasing (e : Sub s u) (h : count d.L u < d.k) :
    Sub (out d s) (out d u) := by
  rintro x (sx | ⟨l, (⟨f,g⟩ | ⟨i,n,w | ⟨b,sub,miss⟩⟩)⟩)
  · exact .inl (e x sx)
  · have fu : ∀ j, ¬ near d u j := fun j q => f j (shrink d e q)
    exact .inr ⟨Nat.lt_of_lt_of_le l (mono d.L e), .inl ⟨fu,d.inc s u h e x g⟩⟩
  · have big := Nat.lt_of_lt_of_le l (mono d.L e)
    by_cases z : ∃ j, near d u j
    · obtain ⟨j,p⟩ := z
      rw [unique d l n (shrink d e p)] at w
      exact (localRule d big p x).mpr (.inr (.inl w))
    · exact .inr ⟨big, .inl ⟨fun j p => z ⟨j,p⟩,d.fill i u h x w⟩⟩
  · have sub' : Sub ((d.site i).U b) u := fun y z => e y (sub y z)
    obtain ⟨big,p⟩ := trigger d h sub'
    exact (localRule d big p x).mpr (.inr (.inr ⟨b,sub',miss⟩))

theorem single (h : count d.L s < d.k)
    (f : Sub ((d.site i).U b) s)
    (only : ∀ c, Sub ((d.site i).U c) s → c = b) : ¬∀ x, out d s x := by
  intro full
  obtain ⟨l,n⟩ := trigger d h f
  have v := d.valid i
  have incl : Sub ((d.site i).M b) s := by
    intro x mx
    rcases (localRule d l n x).mp (full x) with e | wx | ⟨c,sub,no⟩
    · exact e
    · exact False.elim (v.apart b x wx mx)
    · rw [only c sub] at no
      exact False.elim (no mx)
  have := disjoint d.L f incl (fun x e => v.apart b x (v.inside b x e))
  have := v.one b
  omega

theorem double (h : count d.L s < d.k)
    (f : Sub ((d.site i).U false) s) (g : Sub ((d.site i).U true) s) :
    ¬∀ x, out d s x := by
  intro full
  obtain ⟨l,n⟩ := trigger d h f
  have v := d.valid i
  have w : Sub (d.site i).W s :=
    fun x e => (v.cover x e).elim (f x) (g x)
  have incl : Sub (fun x => (d.site i).M false x ∧ (d.site i).M true x) s := by
    intro x mx
    rcases (localRule d l n x).mp (full x) with e | wx | ⟨c,_,no⟩
    · exact e
    · exact w x wx
    · cases c
      · exact False.elim (no mx.1)
      · exact False.elim (no mx.2)
  have := disjoint d.L w incl (fun x e z => v.apart false x e z.1)
  have := v.both
  omega

theorem proper (h : count d.L s < d.k) : ¬∀ x, out d s x := by
  intro full
  apply d.miss s h
  intro x
  rcases full x with e | ⟨_, ⟨_,g⟩ | ⟨i,_,w | ⟨b,f,_⟩⟩⟩
  · exact d.ext s h x e
  · exact g
  · exact d.fill i s h x w
  · exfalso
    by_cases z : Sub ((d.site i).U (!b)) s
    · cases b
      · exact double d h f z full
      · exact double d h z f full
    · apply single d h f _ full
      intro c sub
      cases b <;> cases c <;> first | rfl | exact False.elim (z sub)

theorem forced (i : I) (h : count d.L (d.site i).W < d.k) (x : A) :
    (out d (d.site i).W x ↔ ¬ ((d.site i).M false x ∧ (d.site i).M true x)) ∧
    (out d (d.site i).W x ↔ ∃ b, out d ((d.site i).U b) x) := by
  have v := d.valid i
  obtain ⟨l,n⟩ := trigger d h (v.inside false)
  have upper : out d (d.site i).W x →
      ¬ ((d.site i).M false x ∧ (d.site i).M true x) := by
    intro e m
    rcases (localRule d l n x).mp e with w | w | ⟨b,_,no⟩
    · exact v.apart false x w m.1
    · exact v.apart false x w m.1
    · cases b
      · exact no m.1
      · exact no m.2
  have lower : ¬ ((d.site i).M false x ∧ (d.site i).M true x) →
      ∃ b, out d ((d.site i).U b) x := by
    intro z
    have missing : ∃ b, ¬ (d.site i).M b x := by
      by_cases a : (d.site i).M false x
      · exact ⟨true, fun e => z ⟨a,e⟩⟩
      · exact ⟨false,a⟩
    obtain ⟨b,y⟩ := missing
    have small := Nat.lt_of_le_of_lt (mono d.L (v.inside b)) h
    have refl : Sub ((d.site i).U b) ((d.site i).U b) := fun _ => id
    obtain ⟨big,p⟩ := trigger d small refl
    exact ⟨b, (localRule d big p x).mpr (.inr (.inr ⟨b,refl,y⟩))⟩
  have lift : (∃ b, out d ((d.site i).U b) x) → out d (d.site i).W x := by
    rintro ⟨b,e⟩
    exact increasing d (v.inside b) h x e
  exact ⟨⟨upper,lift ∘ lower⟩,⟨lower ∘ upper,lift⟩⟩

/-- A reserve disjoint from the witnesses lets us realize every old
value. R can have any size strictly between a and k-a. -/
theorem retain (R : Row A) (lo : d.a < count d.L R)
    (hi : d.a + count d.L R < d.k) (ta : d.t ≤ d.a)
    (outside : ∀ i x, R x → ¬ (d.site i).W x)
    (h : count d.L s < d.k) (old : ∀ i x, s x → ¬ (d.site i).W x)
    (stable : d.G (fun x => s x ∨ R x) = d.G s) :
    ∃ u, count d.L u < d.k ∧ out d u = d.G s := by
  have ordinary : ∀ u, d.a < count d.L u → count d.L u < d.k →
      (∀ i x, u x → ¬ (d.site i).W x) → out d u = d.G u := by
    intro u l b away
    have f : ∀ i, ¬ near d u i := by
      intro i n
      have e : Sub u (fun x => u x ∧ ¬ (d.site i).W x) :=
        fun x z => ⟨z,away i x z⟩
      have := mono d.L e
      unfold near at n
      omega
    exact funext fun x => propext (far d l b f x)
  by_cases l : d.a < count d.L s
  · exact ⟨s,h,ordinary s l h old⟩
  · let u := fun x => s x ∨ R x
    have b : count d.L u < d.k := by
      have := union d.L s R
      unfold u
      omega
    have a := Nat.lt_of_lt_of_le lo
      (mono d.L (u := u) (s := R) (fun _ => Or.inr))
    exact ⟨u,b,(ordinary u a b (fun i x => Or.rec (old i x) (outside i x))).trans stable⟩

def erase (s : Row A) (x : A) : Row A := fun y => s y ∧ y ≠ x

theorem dropOne (L : List A) (nd : L.Nodup) (s : Row A) (x : A) :
    count L s ≤ count L (erase s x) + 1 := by
  induction L with
  | nil => simp [count]
  | cons y L ih =>
    obtain ⟨no,nd'⟩ := List.nodup_cons.mp nd
    by_cases e : y = x
    · subst y
      have w : count L s = count L (erase s x) := by
        unfold count
        congr 1
        apply List.filter_congr
        intro z hz
        have ne : z ≠ x := fun eq => no (eq ▸ hz)
        simp [erase,ne]
      by_cases sx : s x <;> simp [count,erase,sx] at w ⊢ <;> omega
    · have w := ih nd'
      by_cases sy : s y <;> simp [count,erase,e,sy] at w ⊢ <;> omega

def Free (F : Row A → Row A) (s : Row A) :=
  ∀ x, s x → ¬F (erase s x) x

/-- Every sufficiently large free set transfers to G. No premise about
the old free sets is needed for this implication. -/
theorem transfer (nd : d.L.Nodup) (lo : d.a + 2 < count d.L s)
    (hi : count d.L s < d.k) (ta : d.t ≤ d.a) (f : Free (out d) s) :
    Free d.G s := by
  have short : ∀ x, count d.L (erase s x) < d.k :=
    fun x => Nat.lt_of_le_of_lt (mono d.L (s := erase s x) (fun _ e => e.1)) hi
  intro x sx old
  have ax := dropOne d.L nd s x
  have l : d.a < count d.L (erase s x) := by omega
  by_cases z : ∃ i, near d (erase s x) i
  · obtain ⟨i,n⟩ := z
    have meet : ∃ y, erase s x y ∧ (d.site i).W y := by
      apply Classical.byContradiction
      intro no
      have e : Sub (erase s x) (fun y => erase s x y ∧ ¬ (d.site i).W y) :=
        fun y v => ⟨v,fun w => no ⟨y,v,w⟩⟩
      have := mono d.L e
      unfold near at n
      omega
    obtain ⟨y,sy,w⟩ := meet
    apply f y sy.1
    have ay := dropOne d.L nd s y
    have ly : d.a < count d.L (erase s y) := by omega
    by_cases r : ∃ j, near d (erase s y) j
    · obtain ⟨j,p⟩ := r
      let u := erase (erase s x) y
      have big : d.a < count d.L u := by
        have := dropOne d.L nd (erase s x) y
        unfold u
        omega
      have a : Sub u (erase s x) := fun _ h => h.1
      have b : Sub u (erase s y) := fun _ h => ⟨h.1.1,h.2⟩
      rw [unique d big (shrink d a n) (shrink d b p)] at w
      exact (localRule d ly p y).mpr (.inr (.inl w))
    · exact (far d ly (short y) (fun j p => r ⟨j,p⟩) y).mpr
        (d.fill i _ (short y) y w)
  · exact f x sx ((far d l (short x) (fun i n => z ⟨i,n⟩) x).mpr old)

end
end BoundaryLift
