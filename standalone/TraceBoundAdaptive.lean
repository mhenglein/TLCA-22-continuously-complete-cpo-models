import Std

namespace Adaptive
variable {A : Type} {f : List A → A → Prop} {P Q : List A → Prop}
  {l : List A} {n : Nat}

/-- Leaves give input witnesses. Internal queries observe only output membership. -/
inductive Tree (f : List A → A → Prop) (l : List A) : Nat → (List A → Prop) → Prop
  | leaf {P : List A → Prop} (s : List A) (h : P s) : Tree f l 0 P
  | fork {P : List A → Prop} {n : Nat} (i : A) (hi : i ∈ l)
      (yes : Tree f l n (fun s => P s ∧ f s i))
      (no : Tree f l n (fun s => P s ∧ ¬f s i)) : Tree f l (n+1) P

theorem Tree.lift {g : List A → A → Prop} {m : List A}
    (t : Tree f l n P) (sub : l ⊆ m)
    (w : ∀ s, P s → ∃ u, Q u ∧ ∀ i ∈ l, (f s i ↔ g u i)) : Tree g m n Q := by
  induction t generalizing Q with
  | leaf s h =>
    obtain ⟨u,hu,_⟩ := w s h
    exact .leaf u hu
  | fork i hi _ _ a b =>
    apply Tree.fork i (sub hi)
    · apply a
      intro s h
      obtain ⟨u,hu,e⟩ := w s h.1
      exact ⟨u,⟨hu,(e i hi).mp h.2⟩,e⟩
    · apply b
      intro s h
      obtain ⟨u,hu,e⟩ := w s h.1
      exact ⟨u,⟨hu,mt (e i hi).mpr h.2⟩,e⟩

structure One (l : List A) (f : List A → A → Prop) : Prop where
  mono : ∀ {s t : List A}, s ⊆ t → t ⊆ l → ∀ i ∈ l, f s i → f t i
  sub : ∀ {s : List A}, s ⊆ l → ∀ i ∈ l, f s i → i ∈ s
  loss : ∀ {s : List A}, s ⊆ l → ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f s i ∨ f s j

variable [DecidableEq A] {b : A}
theorem One.drop (h : One l f) : One (l.erase b) f :=
  ⟨fun st tl i hi => h.mono st (tl.trans List.erase_subset) i (List.erase_subset hi),
   fun sl i hi => h.sub (sl.trans List.erase_subset) i (List.erase_subset hi),
   fun sl => h.loss (sl.trans List.erase_subset)⟩

theorem One.fix (h : One l f) (nd : l.Nodup) (hb : b ∈ l) :
    One (l.erase b) (fun s => f (b::s)) := by
  have sub : ∀ {s : List A}, s ⊆ l.erase b → b::s ⊆ l :=
    fun sl => List.cons_subset.mpr ⟨hb,sl.trans List.erase_subset⟩
  constructor
  · intro s t st tl i hi
    exact h.mono (List.cons_subset_cons _ st) (sub tl) i (List.erase_subset hi)
  · intro s sl i hi fi
    rcases List.mem_cons.mp (h.sub (sub sl) i (List.erase_subset hi) fi) with e|e
    · subst i
      exact absurd hi (List.Nodup.not_mem_erase nd)
    · exact e
  · intro s sl i hi j hj
    exact h.loss (sub sl) i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)

def Plain (A : Type) [DecidableEq A] (n : Nat) :=
  ∀ {l : List A} {f : List A → A → Prop}, l.Nodup → l.length ≤ n → One l f →
    Tree f l (l.length-1) (fun s => s ⊆ l)

theorem conditioned (plain : Plain A n) (nd : l.Nodup) (ln : l.length ≤ n)
    (h : One l f) (up : ∀ {s t : List A}, s ⊆ t → t ⊆ l → P s → P t)
    (good : ∃ j ∈ l, P [j]) (bad : ∀ b ∈ l, ¬P [b] → f [b] b) :
    Tree f l (l.length-1) (fun s => s ⊆ l ∧ P s) := by
  induction n generalizing l f P with
  | zero =>
    obtain ⟨j,hj,_⟩ := good
    have := List.length_pos_of_mem hj
    omega
  | succ n ih =>
    obtain ⟨j,hj,pj⟩ := good
    by_cases small : l.length ≤ 1
    · rw [show l.length-1 = 0 by omega]
      exact .leaf [j] ⟨by simpa using hj,pj⟩
    by_cases free : ∃ b ∈ l, b ≠ j ∧ f [b] b
    · obtain ⟨b,hb,ne,fb⟩ := free
      have bl : [b] ⊆ l := by simpa using hb
      have sl : ∀ {s : List A}, s ⊆ l.erase b → b::s ⊆ l :=
        fun sub => List.cons_subset.mpr ⟨hb,sub.trans List.erase_subset⟩
      have len := List.length_erase_of_mem hb
      have jl := (List.mem_erase_of_ne (Ne.symm ne)).mpr hj
      have pl : Plain A n := fun d e o => plain d (by omega) o
      have pd : ∀ a ∈ l.erase b, ¬P [a] → f [a] a :=
        fun a ha => bad a (List.erase_subset ha)
      have yes := ih (P := fun s => P (b::s)) pl (nd.erase b) (by omega)
        (h.fix nd hb) (fun st tl => up (List.cons_subset_cons _ st) (sl tl))
        ⟨j,jl,up (by simp) (sl (by simpa using jl)) pj⟩ (by
          intro a ha np
          have al : [a] ⊆ l.erase b := by simpa using ha
          exact h.mono (by simp) (sl al) a (List.erase_subset ha)
            (pd a ha (fun pa => np (up (by simp) (sl al) pa))))
      have no := ih pl (nd.erase b) (by omega) h.drop
        (fun st tl => up st (tl.trans List.erase_subset)) ⟨j,jl,pj⟩ pd
      rw [show l.length-1 = (l.erase b).length-1+1 by omega]
      apply Tree.fork b hb
      · apply yes.lift List.erase_subset
        intro s hs
        exact ⟨b::s,⟨⟨sl hs.1,hs.2⟩,h.mono (by simp) (sl hs.1) b hb fb⟩,fun _ _ => Iff.rfl⟩
      · apply no.lift List.erase_subset
        intro s hs
        have sub := hs.1.trans List.erase_subset
        exact ⟨s,⟨⟨sub,hs.2⟩,fun a => nd.not_mem_erase (hs.1 (h.sub sub b hb a))⟩,
          fun _ _ => Iff.rfl⟩
    · have allgood : ∀ b ∈ l, P [b] := by
        intro b hb
        by_cases e : b = j
        · exact e.symm ▸ pj
        exact Classical.byContradiction fun np => free ⟨b,hb,e,bad b hb np⟩
      have pos : 0 < (l.erase j).length := by rw [List.length_erase_of_mem hj]; omega
      obtain ⟨i,hi'⟩ := List.exists_mem_of_length_pos pos
      have hi := List.erase_subset hi'
      have pi := allgood i hi
      have fi : ¬f [i] i := fun a => free ⟨i,hi,by rintro rfl; exact nd.not_mem_erase hi',a⟩
      apply (plain nd ln h).lift (List.Subset.refl _)
      intro s sl
      cases s with
      | nil =>
        have il : [i] ⊆ l := by simpa using hi
        refine ⟨[i],⟨il,pi⟩,?_⟩
        intro a ha
        constructor
        · intro fa
          exact absurd (h.sub sl a ha fa) (by simp)
        · intro fa
          have e : a = i := by simpa using h.sub il a ha fa
          subst a
          contradiction
      | cons a s =>
        exact ⟨_,⟨sl,up (by simp) sl (allgood a (sl (by simp)))⟩,fun _ _ => Iff.rfl⟩

theorem plainAll (A : Type) [DecidableEq A] (n : Nat) : Plain A n := by
  induction n with
  | zero =>
    intro l f _ ln _
    rw [show l.length-1 = 0 by omega]
    exact .leaf [] (by simp)
  | succ n ih =>
    intro l f nd ln h
    by_cases small : l.length ≤ 1
    · rw [show l.length-1 = 0 by omega]
      exact .leaf [] (by simp)
    have pick : ∃ i ∈ l, ∃ j ∈ l.erase i, f [i,j] i := by
      obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos (show 0 < l.length by omega)
      have pos : 0 < (l.erase a).length := by rw [List.length_erase_of_mem ha]; omega
      obtain ⟨b,hb⟩ := List.exists_mem_of_length_pos pos
      have bl := List.erase_subset hb
      have ne : a ≠ b := by rintro rfl; exact nd.not_mem_erase hb
      have ab : [a,b] ⊆ l := by simp [ha,bl]
      rcases h.loss ab a (by simp) b (by simp) ne with fa|fb
      · exact ⟨a,ha,b,hb,fa⟩
      · exact ⟨b,bl,a,(List.mem_erase_of_ne ne).mpr ha,
          h.mono (by simp) (show [b,a] ⊆ l by simp [ha,bl]) b bl fb⟩
    obtain ⟨i,hi,j,hj,fi⟩ := pick
    have sl : ∀ {s : List A}, s ⊆ l.erase i → i::s ⊆ l :=
      fun sub => List.cons_subset.mpr ⟨hi,sub.trans List.erase_subset⟩
    have len := List.length_erase_of_mem hi
    have yes := conditioned (P := fun s => f (i::s) i) ih (nd.erase i) (by omega)
      (h.fix nd hi) (fun st tl => h.mono (List.cons_subset_cons _ st) (sl tl) i hi)
      ⟨j,hj,fi⟩ (by
        intro b hb nf
        have ne : i ≠ b := by rintro rfl; exact nd.not_mem_erase hb
        exact (h.loss (sl (show [b] ⊆ l.erase i by simpa using hb))
          i (by simp) b (by simp) ne).resolve_left nf)
    have no := ih (nd.erase i) (by omega) h.drop
    rw [show l.length-1 = (l.erase i).length-1+1 by omega]
    apply Tree.fork i hi
    · apply yes.lift List.erase_subset
      intro s hs
      exact ⟨i::s,⟨sl hs.1,hs.2⟩,fun _ _ => Iff.rfl⟩
    · apply no.lift List.erase_subset
      intro s hs
      have sub := hs.trans List.erase_subset
      exact ⟨s,⟨sub,fun a => nd.not_mem_erase (hs (h.sub sub i hi a))⟩,fun _ _ => Iff.rfl⟩

theorem oneExtra (nd : l.Nodup) (h : One l f) :
    Tree f l (l.length-1) (fun s => s ⊆ l) :=
  plainAll A l.length nd (Nat.le_refl _) h

#print axioms oneExtra
end Adaptive
