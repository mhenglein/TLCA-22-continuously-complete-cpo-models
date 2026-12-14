import OmissionTwoTreeRoots

/-! Extend the root obstruction to arbitrary increasing contractions.
Select a unique winner per triple with priority for any given label. -/
namespace Independent.OmissionTwo
open WitnessCube FiniteRange Spectrum

variable {A : Type} {v u : List A} {H K : (A → Prop) → A → Prop}
  {s t : A → Prop} {G J F : (A → Prop) → Prop} {x y z a b : A} {k n : Nat}

def Trio (s : A → Prop) :=
  ∃ l : List A, l.Nodup ∧ l.length = 3 ∧ ∀ i, i ∈ l ↔ s i

theorem triple_size (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    Trio (triple x y z) :=
  ⟨[x,y,z],by simp [xy,xz,yz],rfl,fun i => by simp [triple,add,pair]⟩

theorem Trio.eq (a : Trio s) (b : Trio t) (e : incl s t) : s = t := by
  obtain ⟨l,d,n,p⟩ := a
  obtain ⟨u,_,m,q⟩ := b
  apply same e
  intro i hi
  apply Classical.byContradiction
  intro ni
  have nd : (i :: l).Nodup := List.nodup_cons.mpr ⟨fun r => ni ((p _).mp r),d⟩
  have le := nd.length_le_of_subset (l₂ := u) (by
    intro j hj
    apply (q _).mpr
    rcases List.mem_cons.mp hj with rfl|h
    · exact hi
    exact e _ ((p _).mp h))
  rw [List.length_cons] at le
  omega

def Pick (a : A) (s : A → Prop) (i : A) :=
  s i ∧ (i = a ∨ (¬ s a ∧ ∃ p : ∃ j, s j, Classical.choose p = i))

theorem Pick.unique {i j : A} (u : Pick a s i) (w : Pick a s j) : i = j := by
  obtain ⟨si,p⟩ := u
  obtain ⟨sj,q⟩ := w
  rcases p with rfl|⟨na,h,e⟩ <;> rcases q with rfl|⟨nb,k,f⟩
  · rfl
  · exact (nb si).elim
  · exact (na sj).elim
  exact e.symm.trans f

theorem picked (a : A) (p : ∃ i, s i) : ∃ i, Pick a s i := by
  by_cases sa : s a
  · exact ⟨a,sa,.inl rfl⟩
  exact ⟨_,Classical.choose_spec p,.inr ⟨sa,p,rfl⟩⟩

def thin (H : (A → Prop) → A → Prop) (a : A) (s : A → Prop) (i : A) :=
  ∃ t, Trio t ∧ incl t s ∧ Pick a (H t) i

theorem Valid.thin_sub (h : Valid v H) (a : A) (s : A → Prop) :
    incl (thin H a s) (H s) := by
  rintro i ⟨t,_,ts,w⟩
  exact h.inc _ _ ts _ w.1

theorem thin_unique (v : List A) (H : (A → Prop) → A → Prop) (a : A) :
    Unique v (thin H a) := by
  rintro i _ j _ l _ ij il jl ⟨s,u,e,w⟩ ⟨t,p,f,r⟩
  have q := triple_size ij il jl
  rw [u.eq q e] at w
  rw [p.eq q f] at r
  exact ij (w.unique r)

theorem Valid.thin_valid (h : Valid v H) (a : A) : Valid v (thin H a) where
  sub s i hi := h.sub _ _ (h.thin_sub a s i hi)
  inc s t e i w := by
    obtain ⟨r,q,rs,p⟩ := w
    exact ⟨r,q,fun j rj => e j (rs j rj),p⟩
  cap s x y hx hy xy sx sy nx ny z hz sz zx zy := by
    let t := triple x y z
    have ex : ∃ i, H t i := by
      by_cases tx : H t x
      · exact ⟨x,tx⟩
      by_cases ty : H t y
      · exact ⟨y,ty⟩
      exact ⟨z,h.cap t x y hx hy xy (.inl rfl) (.inr (.inl rfl)) tx ty
        z hz (.inr (.inr rfl)) zx zy⟩
    obtain ⟨i,w⟩ := picked a ex
    have mem : thin H a s i :=
      ⟨t,triple_size xy zx.symm zy.symm,tri_sub sx sy sz,w⟩
    rcases h.sub _ _ w.1 with e|e|e
    · exact (nx (e ▸ mem)).elim
    · exact (ny (e ▸ mem)).elim
    exact e ▸ mem

theorem With.keep (w : With v H x y) (xy : x ≠ y) : With v (thin H x) x y := by
  obtain ⟨z,hz,zx,zy,w⟩ := w
  exact ⟨z,hz,zx,zy,_,triple_size xy zx.symm zy.symm,fun _ => id,w,.inl rfl⟩

/-- Choose the priority separately for each of the two possible wins. -/
theorem no_partner (r : Rooted A n) (nd : v.Nodup) (size : v.length ≤ n)
    (len : v.length = k+3) (h : Valid v H) (hx : x ∈ v) (hy : y ∈ v)
    (xy : x ≠ y) (nx : ¬Viable v H k x) (ny : ¬Viable v H k y) :
    ¬With v H x y := by
  intro w
  have lift (i : A) (t : Viable v (thin H x) k i) : Viable v H k i :=
    t.mono (fun s _ => h.thin_sub x s) (fun s _ => h.thin_sub x s i)
  have d := r v _ _ nd size len (h.thin_valid x) (thin_unique _ _ _) x hx y hy xy
    (fun p => nx (lift x p)) (fun p => ny (lift y p))
  exact d.1 (w.keep xy)

theorem one_viable (r : Rooted A n) (nd : v.Nodup) (size : v.length ≤ n)
    (len : v.length = k+3) (h : Valid v H) :
    ∃ i ∈ v, Viable v H k i := by
  classical
  apply Classical.byContradiction
  intro no
  have fail (i) (hi : i ∈ v) : ¬Viable v H k i := fun p => no ⟨i,hi,p⟩
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < v.length by omega)
  obtain ⟨y,hy⟩ : ∃ y, y ∈ v.erase x :=
    List.exists_mem_of_length_pos (by rw [List.length_erase_of_mem hx]; omega)
  obtain ⟨yx,hy⟩ := nd.mem_erase_iff.mp hy
  obtain ⟨z,hz,zx,zy⟩ := outside nd (by omega) x y
  have d : Dead v H x y :=
    ⟨no_partner r nd size len h hx hy yx.symm (fail x hx) (fail y hy),
     no_partner r nd size len h hy hx yx (fail y hy) (fail x hx)⟩
  exact fail z hz (d.viable h nd len hx hy yx.symm hz zx zy)

/-- The positive branch specifies the first question. The negative
branch uses the unrestricted tree in one smaller dimension. -/
theorem trees_step (basic : Trees A n) (r : Rooted A (n+1)) : Trees A (n+1) := by
  classical
  intro v H k nd size len h
  cases k with
  | zero => exact .start (s := fun i => i ∈ v) (fun _ hi => hi) trivial
  | succ k =>
    obtain ⟨x,hx,t⟩ := one_viable r nd size len h
    have l : (v.erase x).length = k+2 := by rw [List.length_erase_of_mem hx]; omega
    have neg := basic _ _ _ (nd.erase x) (by omega) l (h.restrict List.erase_subset)
    exact .ask x hx (neg.absent nd (fun _ _ _ => trivial))
      (t.weaken (fun _ _ w => ⟨trivial,w⟩))

theorem trees_all (A : Type) (n : Nat) : Trees A n ∧ Rooted A n := by
  induction n with
  | zero =>
    constructor <;> intro v H k nd size len <;> omega
  | succ n ih =>
    have root := rooted_step ih.1 ih.2
    exact ⟨trees_step ih.1 root,root⟩

/-- Sharp depth at two losses. -/
theorem forced (nd : v.Nodup) (len : v.length = k+2) (h : Valid v H) :
    Tree v H (fun _ => True) k :=
  (trees_all A v.length).1 v H k nd (Nat.le_refl _) len h

theorem available (nd : v.Nodup) (len : v.length = k+3) (h : Valid v H) :
    ∃ i ∈ v, Viable v H k i :=
  one_viable (trees_all A v.length).2 nd (Nat.le_refl _) len h

/-- If neither of two roots works, every triple containing them has
just its third label as winner. No uniqueness premise is needed. -/
theorem dead_roots (nd : v.Nodup) (len : v.length = k+3) (h : Valid v H)
    (hx : x ∈ v) (hy : y ∈ v) (xy : x ≠ y)
    (nx : ¬Viable v H k x) (ny : ¬Viable v H k y) : Dead v H x y :=
  ⟨no_partner (trees_all A v.length).2 nd (Nat.le_refl _) len h hx hy xy nx ny,
   no_partner (trees_all A v.length).2 nd (Nat.le_refl _) len h hy hx xy.symm ny nx⟩

theorem third_root (nd : v.Nodup) (len : v.length = k+3) (h : Valid v H)
    (hx : x ∈ v) (hy : y ∈ v) (xy : x ≠ y)
    (hz : z ∈ v) (zx : z ≠ x) (zy : z ≠ y) :
    Viable v H k x ∨ Viable v H k y ∨ Viable v H k z := by
  by_cases nx : Viable v H k x
  · exact .inl nx
  by_cases ny : Viable v H k y
  · exact .inr (.inl ny)
  exact .inr (.inr ((dead_roots nd len h hx hy xy nx ny).viable h nd len hx hy xy hz zx zy))

end Independent.OmissionTwo
