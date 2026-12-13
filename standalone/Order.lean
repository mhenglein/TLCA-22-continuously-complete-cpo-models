import Std

/-! Nonempty directed suprema. All index types and carriers may be large. -/

namespace Independent

universe u v w
class Pos (D : Type u) extends LE D where
  refl (x : D) : x ≤ x
  trans {x y z : D} : x ≤ y → y ≤ z → x ≤ z
  anti {x y : D} : x ≤ y → y ≤ x → x = y

variable {D : Type u} [Pos D] {ι : Type v} {κ : Type w}
theorem rr {x : D} : x ≤ x := Pos.refl _
theorem tr {x y z : D} : x ≤ y → y ≤ z → x ≤ z := Pos.trans

def Dir (s : ι → D) := Nonempty ι ∧ ∀ i j, ∃ k, s i ≤ s k ∧ s j ≤ s k
structure Lim (s : ι → D) (x : D) : Prop where
  up (i : ι) : s i ≤ x
  least (y : D) : (∀ i, s i ≤ y) → x ≤ y

class Complete (D : Type u) [Pos D] : Prop where
  sup {ι : Type u} (s : ι → D) : Dir s → ∃ x, Lim s x

def Mono (f : D → D) := ∀ ⦃x y⦄, x ≤ y → f x ≤ f y
structure Cont (f : D → D) : Prop where
  mono : Mono f
  bound {ι : Type u} (s : ι → D) {x : D} : Dir s → Lim s x →
    ∀ y, (∀ i, f (s i) ≤ y) → f x ≤ y

theorem sup [Complete D] {s : ι → D} (d : Dir s) : ∃ x, Lim s x := by
  let r : {y : D // ∃ i, s i = y} → D := Subtype.val
  have dr : Dir r := by
    refine ⟨d.1.elim (fun i => ⟨⟨s i, i, rfl⟩⟩), ?_⟩
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    obtain ⟨k, a, b⟩ := d.2 i j
    exact ⟨⟨s k, k, rfl⟩, a, b⟩
  obtain ⟨x,h⟩ := Complete.sup r dr
  refine ⟨x, fun i => h.up ⟨_, i, rfl⟩, fun y hy => h.least _ ?_⟩
  rintro ⟨_, i, rfl⟩
  exact hy i

theorem Cont.map {s : ι → D} {f : D → D} (hf : Cont f) (d : Dir s) :
    Dir fun i => f (s i) := by
  refine ⟨d.1, fun i j => ?_⟩
  obtain ⟨k, a, b⟩ := d.2 i j
  exact ⟨k, hf.mono a, hf.mono b⟩

theorem Cont.lim {s : ι → D} {x : D} {f : D → D} (hf : Cont f)
    (d : Dir s) (l : Lim s x) : Lim (fun i => f (s i)) (f x) := by
  refine ⟨fun i => hf.mono (l.up i), fun y hy => ?_⟩
  let r : {z : D // ∃ i, s i = z} → D := Subtype.val
  apply hf.bound r _ _ y
  · rintro ⟨_, i, rfl⟩
    exact hy i
  · refine ⟨d.1.elim (fun i => ⟨⟨s i, i, rfl⟩⟩), ?_⟩
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    obtain ⟨k, a, b⟩ := d.2 i j
    exact ⟨⟨s k, k, rfl⟩, a, b⟩
  · refine ⟨?_, fun z hz => l.least _ (fun i => hz ⟨_,i,rfl⟩)⟩
    rintro ⟨_, i, rfl⟩
    exact l.up i

theorem cid : Cont (fun x : D => x) := ⟨fun _ _ h => h, fun _ _ _ l => l.least⟩
theorem constC (a : D) : Cont (fun _ => a) :=
  ⟨fun _ _ _ => rr, fun _ _ d _ _ h => d.1.elim h⟩
theorem Cont.comp {f g : D → D} (hf : Cont f) (hg : Cont g) :
    Cont (fun x => f (g x)) :=
  ⟨fun _ _ h => hf.mono (hg.mono h),
    fun _ _ d l => (hf.lim (hg.map d) (hg.lim d l)).least⟩

def Compact (x : D) := ∀ {ι : Type u} (s : ι → D) {y : D},
  Dir s → Lim s y → x ≤ y → ∃ i, x ≤ s i

structure Lower (P : D → Prop) : Prop where
  down {x y} : x ≤ y → P y → P x
  lim {ι : Type u} (s : ι → D) {x : D} : Dir s → Lim s x → (∀ i, P (s i)) → P x

theorem below (c : D) : Lower (fun x => x ≤ c) :=
  ⟨fun h k => tr h k, fun _ _ _ l => l.least _⟩

theorem avoids {c : D} (hc : Compact c) : Lower (fun x => ¬ c ≤ x) := by
  refine ⟨fun h k j => k (tr j h), fun s _ d l hs h => ?_⟩
  obtain ⟨i,a⟩ := hc s d l h
  exact hs i a

theorem Lower.pre {P : D → Prop} {f : D → D} (hp : Lower P) (hf : Cont f) :
    Lower (fun x => P (f x)) :=
  ⟨fun h => hp.down (hf.mono h), fun _ _ d l => hp.lim _ (hf.map d) (hf.lim d l)⟩

theorem Lower.both {P Q : D → Prop} (hp : Lower P) (hq : Lower Q) :
    Lower (fun x => P x ∧ Q x) :=
  ⟨fun h k => ⟨hp.down h k.1, hq.down h k.2⟩, fun s _ d l h =>
    ⟨hp.lim s d l (fun i => (h i).1), hq.lim s d l (fun i => (h i).2)⟩⟩

theorem Lower.either {P Q : D → Prop} (hp : Lower P) (hq : Lower Q) :
    Lower (fun x => P x ∨ Q x) := by
  refine ⟨fun h k => k.imp (hp.down h) (hq.down h), fun s _ d l h => ?_⟩
  by_cases a : ∀ i, P (s i)
  · exact .inl (hp.lim s d l a)
  · obtain ⟨i,hi⟩ := Classical.not_forall.mp a
    refine .inr (hq.lim s d l fun j => ?_)
    obtain ⟨k,b,c⟩ := d.2 i j
    exact hq.down c ((h k).resolve_left fun u => hi (hp.down b u))

theorem lowerAll {P : ι → D → Prop} (hp : ∀ i, Lower (P i)) :
    Lower (fun x => ∀ i, P i x) :=
  ⟨fun h k i => (hp i).down h (k i), fun s _ d l h i => (hp i).lim s d l (fun j => h j i)⟩

open Classical in
theorem Lower.branch {P : D → Prop} (hp : Lower P) {f g : D → D}
    (hf : Cont f) (hg : Cont g) (fg : ∀ x, P x → f x ≤ g x) :
    Cont (fun x => if P x then f x else g x) := by
  constructor
  · intro x y h
    dsimp only
    split <;> rename_i hx <;> split <;> rename_i hy
    · exact hf.mono h
    · exact tr (fg x hx) (hg.mono h)
    · exact (hx (hp.down h hy)).elim
    · exact hg.mono h
  · intro ι s x d l y a
    split
    · rename_i k
      apply hf.bound s d l y
      exact fun i => by simpa only [ite_eq_left (hp.down (l.up i) k)] using a i
    · rename_i k
      obtain ⟨i,hi⟩ := Classical.not_forall.mp (fun h => k (hp.lim s d l h))
      apply hg.bound s d l y
      intro j
      obtain ⟨r,b,c⟩ := d.2 i j
      refine tr (hg.mono c) ?_
      simpa only [ite_eq_right (fun p => hi (hp.down b p))] using a r

end Independent
