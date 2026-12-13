import SevenGround

/-! Four maps defined by deleting a label and shifting a neighbouring
label into its place, or deleting a label alone. Their rows determine
the order of the four faces even though the tests are unnamed. -/
namespace Independent.Seven.Ground
attribute [local simp] le_order
open FiniteRange

def table (p q r s pq pr ps qr qs rs : E) : E → E
  | .zero => .zero
  | .a => p | .b => q | .c => r | .d => s
  | .ab => pq | .ac => pr | .ad => ps | .bc => qr | .bd => qs | .cd => rs

-- A, B and C are the three possible deleted labels in adjacent moves.
def first := table .zero .a .c .d  .a .c  .d  .ac .ad .cd
def second := table .a .zero .b .d  .a .ab .ad .b  .d  .bd
def third := table .a .b .zero .c  .ab .a .ac .b  .bc .c

def bad := table .b .c .d .zero  .bc .bd .b  .cd .c .d
def good := table .zero .b .c .d  .b .c .d .bc .bd .cd

private def decideOrder (x y : E) : Decidable (x ≤ y) := by
  change Decidable (order x y)
  cases x <;> cases y <;> simp only [order] <;> infer_instance

local instance orderDec : DecidableRel (fun x y : E => x ≤ y) := decideOrder

private theorem fromTable {f : E → E}
    (h : ∀ x ∈ all, ∀ y ∈ all, x ≤ y → f x ≤ f y) : Mono f :=
  fun x y => h x (mem_all x) y (mem_all y)

theorem firstMono : Mono first := fromTable (by decide)
theorem secondMono : Mono second := fromTable (by decide)
theorem thirdMono : Mono third := fromTable (by decide)
theorem badMono : Mono bad := fromTable (by decide)
theorem goodMono : Mono good := fromTable (by decide)

private def Head (f : E → E) (i : Fin 3) :=
  let s := triple i
  Triple (f (atom s.1)) (f (atom s.2.1)) (f (atom s.2.2)) ∨
  ∃ k, k ≤ i ∧ f (atom s.1) = atom (triple k).1 ∧ f (atom s.2.1) = atom (triple k).2.1 ∧
    f (atom s.2.2) = atom (triple k).2.2

private theorem keepsOf {f : E → E} (m : Mono f) (w : Head f 0 ∧ Head f 1 ∧ Head f 2) :
    Keeps groundTests f := by
  have ok (i) : Head f i := by
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
    · exact w.1
    · exact w.2.1
    · exact w.2.2
  intro j x y z h
  rcases h with ⟨p,u,v,t⟩ | ⟨i,hij,k⟩
  · exact .inl ⟨f p,m u,m v,m t⟩
  rcases ok i with ⟨p,u,v,t⟩ | ⟨l,li,u,v,t⟩
  · left
    refine ⟨p,?_⟩
    rcases k with h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl⟩ <;>
      exact ⟨by assumption,by assumption,by assumption⟩
  right
  refine ⟨l,Fin.le_trans li hij,?_⟩
  rcases k with h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl⟩ <;>
    simp [Perm,u,v,t]

theorem firstKeep : Keeps groundTests first :=
  keepsOf firstMono ⟨.inl ⟨.ac,by decide⟩,.inl ⟨.ad,by decide⟩,.inl ⟨.cd,by decide⟩⟩

theorem secondKeep : Keeps groundTests second :=
  keepsOf secondMono ⟨.inl ⟨.ab,by decide⟩,.inl ⟨.ad,by decide⟩,
    .inr ⟨1,by decide,rfl,rfl,rfl⟩⟩

theorem thirdKeep : Keeps groundTests third :=
  keepsOf thirdMono ⟨.inl ⟨.ab,by decide⟩,.inr ⟨0,by decide,rfl,rfl,rfl⟩,.inl ⟨.ac,by decide⟩⟩

theorem goodKeep : Keeps groundTests good :=
  keepsOf goodMono ⟨.inl ⟨.bc,by decide⟩,.inl ⟨.bd,by decide⟩,.inl ⟨.cd,by decide⟩⟩

theorem badSmall : AtMost 7 bad := by
  refine ⟨[.zero,.b,.c,.d,.bc,.bd,.cd],Nat.le_refl _,?_⟩
  intro x
  cases x <;> decide

theorem goodBelow (x) : good x ≤ x := by cases x <;> decide

theorem same (v) : Occurs bad v ↔ Occurs good v := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨bad x,by cases x <;> rfl⟩
  rintro ⟨x,rfl⟩
  let p := table .zero .a .b .c .a .b .c .ab .ac .bc
  exact ⟨p x,by cases x <;> rfl⟩

theorem badFails : ¬ Keeps groundTests bad := by
  intro h
  have r : groundTests.rel 0 .a .b .c := .inr ⟨0,by decide,.inl ⟨rfl,rfl,rfl⟩⟩
  have m : groundRel 0 .b .c .d := h r
  rcases m with ⟨x,hx⟩ | ⟨i,hi,e⟩
  · cases x <;> simp [order] at hx
  have k : i = 0 := by omega
  subst i
  simp [Perm,triple,atom] at e

end Independent.Seven.Ground
