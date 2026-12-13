import TraceBound
import TraceBoundAdaptive

/-! From input witnesses to counting any list covering the output patterns. -/
namespace Adaptive
variable {A X : Type} {l : List A} {f : List A → A → Prop}
  {P : List A → Prop} {n : Nat}

def Covers (f : List A → A → Prop) (l : List A) (P : List A → Prop)
    (bit : A → X → Bool) (xs : List X) : Prop :=
  ∀ s, P s → ∃ x ∈ xs, ∀ i ∈ l, bit i x = true ↔ f s i

theorem Tree.cover (t : Tree f l n P) (bit : A → X → Bool) (xs : List X)
    (h : Covers f l P bit xs) : TraceBound.tree bit n xs := by
  induction t generalizing xs with
  | leaf s hs =>
    obtain ⟨x,hx,_⟩ := h s hs
    exact List.ne_nil_of_mem hx
  | fork i hi _ _ yes no =>
    refine ⟨i, yes _ ?_, no _ ?_⟩
    · intro s hs
      obtain ⟨x,hx,e⟩ := h s hs.1
      exact ⟨x,List.mem_filter.mpr ⟨hx,(e i hi).mpr hs.2⟩,e⟩
    · intro s hs
      obtain ⟨x,hx,e⟩ := h s hs.1
      have b : bit i x ≠ true := mt (e i hi).mp hs.2
      exact ⟨x,List.mem_filter.mpr ⟨hx,by simp [b]⟩,e⟩

/-- Use a list with one entry per distinct output for the image bound. -/
theorem oneExtraCount [DecidableEq A] (nd : l.Nodup) (h : One l f)
    (bit : A → X → Bool) (xs : List X)
    (c : Covers f l (fun s => s ⊆ l) bit xs) :
    2 ^ (l.length - 1) ≤ xs.length :=
  TraceBound.treeCount bit _ xs ((oneExtra nd h).cover bit xs c)

section Controls
private def keepTrue (s : List Bool) (i : Bool) : Prop := i = true ∧ i ∈ s

private theorem losesOne : One [true,false] keepTrue := by
  constructor
  · exact fun st _ _ _ h => ⟨h.1,st h.2⟩
  · exact fun _ _ _ h => h.2
  · intro s _ i hi j hj ne
    cases i <;> cases j <;> simp_all [keepTrue]

private def readBit (i : Bool) (p : Bool × Bool) := if i then p.1 else p.2

-- Two answer patterns occur. A duplicate and an unused pattern do no harm.
example : 2 ^ ([true,false].length - 1) ≤
    [(true,false),(false,false),(true,false),(true,true)].length := by
  apply oneExtraCount (l := [true,false]) (by decide) losesOne readBit
  intro s _
  by_cases h : true ∈ s
  · refine ⟨(true,false),by simp,?_⟩
    intro i _
    cases i <;> simp [readBit,keepTrue,h]
  · refine ⟨(false,false),by simp,?_⟩
    intro i _
    cases i <;> simp [readBit,keepTrue,h]

example : ¬ Covers keepTrue [true,false] (fun s => s ⊆ [true,false])
    readBit [(false,false)] := by
  intro h
  have := oneExtraCount (by decide) losesOne _ _ h
  simp at this
end Controls

#print axioms Tree.cover
#print axioms oneExtraCount
end Adaptive
