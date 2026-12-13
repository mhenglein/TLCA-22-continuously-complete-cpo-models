import UniformStage

/-! r+1 labels. Every ground point omits two distinct labels.
A frame enumerates all the labels but one. Relabelling an entire frame
will let us test which movements of the missing label preserve the tests. -/
namespace Independent.Uniform.Ground
open FiniteRange
variable {r : Nat}

abbrev Label (r : Nat) := Fin (r+1)

structure E (r : Nat) where
  has : Label r → Prop
  miss : ∃ a b, a ≠ b ∧ ¬ has a ∧ ¬ has b

theorem ext {x y : E r} (h : ∀ a, x.has a ↔ y.has a) : x = y := by
  cases x; cases y
  congr
  exact funext fun a => propext (h a)

instance : Pos (E r) where
  le x y := ∀ a, x.has a → y.has a
  refl _ _ h := h
  trans p q a h := q a (p a h)
  anti p q := ext (fun a => ⟨p a,q a⟩)

def zero (h : 2 ≤ r) : E r :=
  ⟨fun _ => False,⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp,not_false,not_false⟩⟩

theorem least (h : 2 ≤ r) (x : E r) : zero h ≤ x := fun _ p => False.elim p

def atom (h : 2 ≤ r) (a : Label r) : E r :=
  ⟨fun b => b = a,by
    let i : Label r := ⟨0,by omega⟩
    let j : Label r := ⟨1,by omega⟩
    let k : Label r := ⟨2,by omega⟩
    have ij : i ≠ j := fun e => absurd (congrArg Fin.val e) (by decide : (0:Nat) ≠ 1)
    have ik : i ≠ k := fun e => absurd (congrArg Fin.val e) (by decide : (0:Nat) ≠ 2)
    have jk : j ≠ k := fun e => absurd (congrArg Fin.val e) (by decide : (1:Nat) ≠ 2)
    by_cases e : i = a
    · subst a; exact ⟨j,k,jk,Ne.symm ij,Ne.symm ik⟩
    by_cases f : j = a
    · subst a; exact ⟨i,k,ik,e,Ne.symm jk⟩
    exact ⟨i,j,ij,e,f⟩⟩

theorem atom_le (h : 2 ≤ r) (a : Label r) (x : E r) : atom h a ≤ x ↔ x.has a := by
  constructor
  · exact fun u => u a rfl
  · intro u b e
    change b = a at e
    exact e.symm ▸ u

theorem atom_inj {h : 2 ≤ r} {a b : Label r} (e : atom h a = atom h b) : a = b :=
  (atom_le h a (atom h b)).mp (e ▸ rr)

structure Frame (a : Label r) (v : Fin r → Label r) : Prop where
  inj : ∀ ⦃i k⦄, v i = v k → i = k
  avoid : ∀ i, v i ≠ a
  onto : ∀ b, b ≠ a → ∃ i, v i = b

/-- Exclude a by sending its former position to the last label. -/
def layout (a : Label r) (i : Fin r) : Label r :=
  if i.val = a.val then Fin.last r else i.castSucc

theorem frame (a : Label r) : Frame a (layout a) := by
  constructor
  · intro i k e
    unfold layout at e
    split at e <;> split at e <;> simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc] at e <;> omega
  · intro i
    unfold layout
    split <;> simp only [Ne,Fin.ext_iff, Fin.val_last, Fin.val_castSucc] <;> omega
  · intro b ne
    by_cases k : b.val < r
    · exact ⟨⟨b.val,k⟩,by unfold layout; split <;> simp_all [Fin.ext_iff]⟩
    have ne' : b.val ≠ a.val := fun e => ne (Fin.ext e)
    have ba := b.isLt
    have aa := a.isLt
    have p : a.val < r := by omega
    refine ⟨⟨a.val,p⟩,?_⟩
    simp only [layout,ite_true,Fin.ext_iff,Fin.val_last]
    omega

def Rel (h : 2 ≤ r) (j : Fin r) (x : Fin r → E r) :=
  Bounded x ∨ ∃ (a : Label r) (v : Fin r → Label r),
    a.val ≤ j.val ∧ Frame a v ∧ ∀ i, x i = atom h (v i)

def Pres (h : 2 ≤ r) (f : E r → E r) :=
  ∀ ⦃j x⦄, Rel h j x → Rel h j (fun i => f (x i))

end Independent.Uniform.Ground
