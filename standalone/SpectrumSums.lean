import SpectrumGap

/-! Incidence counts over finite lists. Only the list of columns needs
deduplication. A symmetric loop-free relation has even total size. -/
namespace Independent.Spectrum
open FiniteRange
universe u v
variable {A : Type u} {B : Type v}

def tot : List A → (A → Nat) → Nat
  | [], _ => 0
  | i :: l, f => f i + tot l f

theorem sumLe {l : List A} {f g : A → Nat} (h : ∀ i, i ∈ l → f i ≤ g i) :
    tot l f ≤ tot l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    exact Nat.add_le_add (h i (by simp)) (ih fun j m => h j (List.mem_cons_of_mem i m))

theorem sumEq {l : List A} {f g : A → Nat} (h : ∀ i, i ∈ l → f i = g i) :
    tot l f = tot l g :=
  Nat.le_antisymm (sumLe fun i m => Nat.le_of_eq (h i m))
    (sumLe fun i m => Nat.le_of_eq (h i m).symm)

theorem sumFixed (l : List A) (k : Nat) : tot l (fun _ => k) = l.length * k := by
  induction l with
  | nil => simp [tot]
  | cons a l ih => simp [tot,ih,Nat.succ_mul,Nat.add_comm]

theorem sumLo {l : List A} {f : A → Nat} {k} (h : ∀ i, i ∈ l → k ≤ f i) :
    l.length * k ≤ tot l f := by rw [← sumFixed]; exact sumLe h

theorem sumHi {l : List A} {f : A → Nat} {k} (h : ∀ i, i ∈ l → f i ≤ k) :
    tot l f ≤ l.length * k := by rw [← sumFixed]; exact sumLe h

theorem sumPlus (l : List A) (f g : A → Nat) :
    tot l (fun i => f i + g i) = tot l f + tot l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [tot,ih]
    omega

theorem swap (l : List A) (b : List B) (f : A → B → Nat) :
    tot l (fun i => tot b (f i)) = tot b (fun j => tot l (fun i => f i j)) := by
  induction l with
  | nil => simp [tot,sumFixed]
  | cons a l ih =>
    simp only [tot,ih]
    exact (sumPlus _ _ _).symm

open Classical
noncomputable def one (p : Prop) : Nat := if p then 1 else 0

noncomputable def select (l : List A) (p : A → Prop) :=
  l.filter (fun i => decide (p i))

theorem selected {l : List A} {p : A → Prop} {i} :
    i ∈ select l p ↔ i ∈ l ∧ p i := by simp [select]

theorem selectedND {l : List A} {p : A → Prop} (d : l.Nodup) : (select l p).Nodup :=
  d.sublist List.filter_sublist

theorem card (l : List A) (p : A → Prop) :
    tot l (fun i => one (p i)) = (select l p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [tot,ih]
    by_cases h : p a <;> simp [one,h,select,Nat.add_comm]

theorem hits {l v : List A} (p : A → Prop) (d : v.Nodup)
    (a : ∀ i, i ∈ v → i ∈ l ∧ p i) : v.length ≤ tot l (fun i => one (p i)) := by
  rw [card]
  exact count d fun i m => selected.mpr (a i m)

theorem uniqueCover (l : List A) : ∃ v : List A, v.Nodup ∧ ∀ i, i ∈ v ↔ i ∈ l := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    obtain ⟨v,d,m⟩ := ih
    by_cases h : a ∈ v
    · refine ⟨v,d,fun i => ?_⟩
      rw [List.mem_cons,← m]
      exact ⟨Or.inr,fun w => w.elim (fun e => e.symm ▸ h) id⟩
    exact ⟨a :: v,List.nodup_cons.mpr ⟨h,d⟩,fun i => by simp [m]⟩

theorem parity (l : List A) (f : A → A → Nat) (diag : ∀ i, f i i = 0)
    (sym : ∀ i j, f i j = f j i) :
    ∃ k : Nat, tot l (fun i => tot l (f i)) = 2 * k := by
  induction l with
  | nil => exact ⟨0,rfl⟩
  | cons a l ih =>
    obtain ⟨k,e⟩ := ih
    refine ⟨k + tot l (f a),?_⟩
    have s : tot l (fun i => f i a) = tot l (f a) := sumEq fun i _ => sym i a
    simp only [tot,diag]
    rw [sumPlus,s,e]
    omega

end Independent.Spectrum
