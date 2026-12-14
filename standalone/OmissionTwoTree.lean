import OmissionTwo

/-! A yes answer holds at the lower endpoint of an interval.
A no answer holds even at its upper endpoint. At depth zero
we still need a witness satisfying all accumulated requirements. -/
namespace Independent.OmissionTwo
open WitnessCube FiniteRange Spectrum

variable {A : Type} {v u : List A} {H K : (A → Prop) → A → Prop}
  {s t : A → Prop} {G J F : (A → Prop) → Prop} {x y z a b : A} {k n : Nat}

inductive Tree (v : List A) (H : (A → Prop) → A → Prop) :
    ((A → Prop) → Prop) → Nat → Prop
  | start {s : A → Prop} {G : (A → Prop) → Prop} (sv : On v s) (sat : G s) : Tree v H G 0
  | ask {G : (A → Prop) → Prop} {k : Nat} (x : A) (hx : x ∈ v)
      (no : Tree v H (fun s => G s ∧ ¬s x) k)
      (yes : Tree v H (fun s => G s ∧ H s x) k) : Tree v H G (k+1)

theorem Tree.lift (p : Tree v H G k) (e : v ⊆ u)
    (f : ∀ s, On v s → G s → ∃ t, On u t ∧ J t ∧
      ∀ i ∈ v, (¬s i → ¬t i) ∧ (H s i → K t i)) : Tree u K J k := by
  induction p generalizing J with
  | start sv sat =>
    obtain ⟨_,tv,j,_⟩ := f _ sv sat
    exact .start tv j
  | ask x hx _ _ no yes =>
    apply Tree.ask x (e hx)
    · apply no
      intro s sv gs
      obtain ⟨t,tv,j,w⟩ := f _ sv gs.1
      exact ⟨t,tv,⟨j,(w x hx).1 gs.2⟩,w⟩
    apply yes
    intro s sv gs
    obtain ⟨t,tv,j,w⟩ := f _ sv gs.1
    exact ⟨t,tv,⟨j,(w x hx).2 gs.2⟩,w⟩

theorem Tree.weaken (p : Tree v H G k) (e : ∀ s, On v s → G s → J s) :
    Tree v H J k :=
  p.lift (List.Subset.refl _) fun s sv gs => ⟨s,sv,e _ sv gs,fun _ _ => ⟨id,id⟩⟩

theorem Tree.mono (p : Tree v H G k) (e : ∀ s, On v s → incl (H s) (K s))
    (j : ∀ s, On v s → G s → J s) : Tree v K J k :=
  p.lift (List.Subset.refl _) fun s sv gs => ⟨s,sv,j _ sv gs,fun i _ => ⟨id,e s sv i⟩⟩

section
variable [DecidableEq A]

theorem Tree.place (p : Tree (v.erase x) (pos H x) G k)
    (nd : v.Nodup) (hx : x ∈ v)
    (j : ∀ s, On (v.erase x) s → G s → J (add x s)) : Tree v H J k := by
  apply p.lift List.erase_subset
  intro s sv gs
  refine ⟨add x s,sv.with hx,j _ sv gs,fun i hi => ⟨?_,fun w => w.2⟩⟩
  exact fun ni h => ni (h.resolve_left (nd.mem_erase_iff.mp hi).1)

theorem Tree.absent (p : Tree (v.erase x) H G k)
    (nd : v.Nodup) (h : ∀ s, On (v.erase x) s → G s → J s) :
    Tree v H (fun s => J s ∧ ¬s x) k := by
  apply p.lift List.erase_subset
  intro s sv gs
  exact ⟨s,sv.down,⟨h _ sv gs,fun m => nd.not_mem_erase (sv x m)⟩,fun _ _ => ⟨id,id⟩⟩

theorem Tree.split (nd : v.Nodup) (hx : x ∈ v)
    (p : Tree (v.erase x) H F k) (q : Tree (v.erase x) (pos H x) J k)
    (no : ∀ s, On (v.erase x) s → F s → G s)
    (yes : ∀ s, On (v.erase x) s → J s → G (add x s) ∧ H (add x s) x) :
    Tree v H G (k+1) :=
  .ask x hx (p.absent nd no) (q.place nd hx yes)

end

/-- Any list meeting all required intervals suffices. -/
theorem Tree.count (p : Tree v H G k) (rows : List (A → Prop))
    (cov : ∀ s, On v s → G s → ∃ r ∈ rows, incl (H s) r ∧ incl r s) :
    2^k ≤ rows.length := by
  classical
  induction p generalizing rows with
  | start sv sat =>
    obtain ⟨_,mem,_⟩ := cov _ sv sat
    exact List.length_pos_of_mem mem
  | ask x hx _ _ no yes =>
    let bit (r : A → Prop) := decide (r x)
    have left := no (rows.filter fun r => !(bit r)) (by
      intro s sv gs
      obtain ⟨r,mem,e,f⟩ := cov _ sv gs.1
      have nr : ¬r x := fun w => gs.2 (f x w)
      exact ⟨r,List.mem_filter.mpr ⟨mem,by simp [bit,nr]⟩,e,f⟩)
    have right := yes (rows.filter bit) (by
      intro s sv gs
      obtain ⟨r,mem,e,f⟩ := cov _ sv gs.1
      have rx := e x gs.2
      exact ⟨r,List.mem_filter.mpr ⟨mem,by simp [bit,rx]⟩,e,f⟩)
    rw [Nat.pow_succ]
    have := partition rows bit
    omega

/-- On any path at most k labels are answered negatively. Enlarge
each witness to include all other labels, preserving upward demands. -/
theorem Tree.fill (p : Tree v H G k) (h : Valid v H)
    (u : List A) (nd : u.Nodup) (sub : u ⊆ v) (room : k+2 ≤ u.length)
    (inc : ∀ s t, On v s → On v t → incl s t →
      (∀ i, t i → ¬s i → i ∈ u) → G s → G t) :
    Tree v H (fun s => G s ∧ TwoIn (fun _ => True) s) k := by
  classical
  induction p generalizing u with
  | @start s G sv sat =>
    let t (i : A) := s i ∨ i ∈ u
    have tv : On v t := fun i ti => ti.elim (sv i) (fun hi => sub hi)
    have a := inc _ t sv tv (fun _ hi => .inl hi) (fun _ ti n => ti.resolve_left n) sat
    obtain ⟨x,y,w,rfl⟩ : ∃ x y w, u = x :: y :: w := by
      cases u with
      | nil => simp at room
      | cons x l =>
        cases l with
        | nil => simp at room
        | cons y w => exact ⟨_,_,_,rfl⟩
    exact Tree.start tv ⟨a,x,y,trivial,trivial,.inr List.mem_cons_self,
      .inr (List.mem_cons_of_mem _ List.mem_cons_self),
      fun e => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl e))⟩
  | ask x hx _ _ no yes =>
    apply Tree.ask x hx
    · have len : u.length ≤ (u.erase x).length+1 := by
        by_cases m : x ∈ u
        · rw [List.length_erase_of_mem m]; omega
        rw [List.erase_of_not_mem m]; omega
      have r := no (u.erase x) (nd.erase x) (List.erase_subset.trans sub) (by omega) (by
        intro s t sv tv e f gs
        refine ⟨inc s t sv tv e (fun i ti ni => List.erase_subset (f i ti ni)) gs.1,?_⟩
        exact fun tx => nd.not_mem_erase (f x tx gs.2))
      exact r.weaken fun _ _ g => ⟨⟨g.1.1,g.2⟩,g.1.2⟩
    have r := yes u nd sub (by omega) (by
      intro s t sv tv e f gs
      exact ⟨inc s t sv tv e f gs.1,h.inc _ _ e _ gs.2⟩)
    exact r.weaken fun _ _ g => ⟨⟨g.1.1,g.2⟩,g.1.2⟩

end Independent.OmissionTwo
