import CubeCount
import CubeObstruction

/-! A split truncated cube on any nonempty sublist of a minimal obstruction.
The indices outside the sublist must all pass the projection test. -/

namespace Independent.WitnessCube
universe u
variable {A D X : Type u} [Pos D] [Pos X]

structure Preserves (g : D → X) : Prop where
  mono : ∀ ⦃x y⦄, x ≤ y → g x ≤ g y
  lim {I : Type u} {s : I → D} {x} : Dir s → Lim s x → Lim (fun i => g (s i)) (g x)

theorem compose {p : D → X} {e : X → D} (a : Preserves p) (b : Preserves e) :
    Cont (fun x => e (p x)) := by
  refine ⟨fun _ _ h => b.mono (a.mono h),?_⟩
  intro I s x d l
  have dp : Dir (fun j => p (s j)) := by
    refine ⟨d.1,fun i j => ?_⟩
    obtain ⟨k,u,v⟩ := d.2 i j
    exact ⟨k,a.mono u,a.mono v⟩
  exact (b.lim dp (a.lim d l)).least

private theorem together {I : Type u} {s : I → D} (d : Dir s) (v : A → D)
    (P : A → Prop) (xs : List A)
    (h : ∀ i, i ∈ xs → P i → ∃ j, v i ≤ s j) :
    ∃ j, ∀ i, i ∈ xs → P i → v i ≤ s j := by
  induction xs with
  | nil =>
    obtain ⟨j⟩ := d.1
    exact ⟨j,by simp⟩
  | cons a xs ih =>
    obtain ⟨j,hj⟩ := ih (fun i hi => h i (List.mem_cons_of_mem a hi))
    by_cases q : P a
    · obtain ⟨k,hk⟩ := h a (by simp) q
      obtain ⟨r,jr,kr⟩ := d.2 j k
      refine ⟨r,fun i hi pi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact tr hk kr
      · exact tr (hj i hi pi) jr
    · refine ⟨j,fun i hi pi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (q pi).elim
      · exact hj i hi pi

structure Face (v : A → D) (ys t : List A) : Prop where
  ob : Obstruction v ys
  sub : ∀ i, i ∈ t → i ∈ ys
  some : ∃ i, i ∈ t
  unique : t.Nodup
  small : ∀ i, i ∈ ys → Compact (v i)

namespace Face
variable {v : A → D} {ys t : List A} (a : Face v ys t)

def Active (v : A → D) (ys t : List A) (x : D) (i : A) :=
  i ∈ t ∧ v i ≤ x ∧ ∀ j, j ∈ ys → j ∉ t → v j ≤ x

def project (a : Face v ys t) (x : D) : Cube t where
  has := Active v ys t x
  sub _ h := h.1
  miss := by
    apply Classical.byContradiction
    intro no
    have all : ∀ i, i ∈ t → Active v ys t x i :=
      fun i hi => Classical.byContradiction fun n => no ⟨i,hi,n⟩
    obtain ⟨k,hk⟩ := a.some
    apply a.ob.no
    refine ⟨x,fun i hi => ?_⟩
    by_cases m : i ∈ t
    · exact (all i m).2.1
    · exact (all k hk).2.2 i hi m

theorem projectCont : Preserves a.project := by
  have mono : ∀ ⦃x y : D⦄, x ≤ y → a.project x ≤ a.project y := by
    intro x y e i h
    exact ⟨h.1,tr h.2.1 e,fun j hj n => tr (h.2.2 j hj n) e⟩
  refine ⟨mono,?_⟩
  intro I s x d l
  refine ⟨fun i => mono (l.up i),fun z hz i h => ?_⟩
  obtain ⟨j,hj⟩ := a.small i (a.sub i h.1) s d l h.2.1
  obtain ⟨k,hk⟩ := together d v (fun b => b ∉ t) ys
    (fun b hb n => a.small b hb s d l (h.2.2 b hb n))
  obtain ⟨r,jr,kr⟩ := d.2 j k
  exact hz r i ⟨h.1,tr hj jr,fun b hb n => tr (hk b hb n) kr⟩

def Used (v : A → D) (ys : List A) (q : Cube t) (d : D) :=
  ∃ i, i ∈ ys ∧ (i ∉ t ∨ q.has i) ∧ v i = d

include a in
theorem existsJoin (bc : BC D) (q : Cube t) : ∃ z, Join (Used v ys q) z := by
  obtain ⟨i,hi,miss⟩ := q.miss
  obtain ⟨p,hp⟩ := a.ob.drop i (a.sub i hi)
  apply bc
  refine ⟨p,?_⟩
  rintro _ ⟨j,hj,h,rfl⟩
  apply hp j hj
  intro e
  subst j
  exact h.elim (fun n => n hi) miss

noncomputable def embed (a : Face v ys t) (bc : BC D) (q : Cube t) :=
  (a.existsJoin bc q).choose

theorem embedJoin (bc : BC D) (q : Cube t) : Join (Used v ys q) (a.embed bc q) :=
  (a.existsJoin bc q).choose_spec

theorem inc (bc : BC D) (q : Cube t) (i) (h : i ∈ ys) (m : i ∉ t ∨ q.has i) :
    v i ≤ a.embed bc q := (a.embedJoin bc q).up _ ⟨i,h,m,rfl⟩

theorem split (bc : BC D) (q : Cube t) : a.project (a.embed bc q) = q := by
  apply Cube.ext
  intro i
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    obtain ⟨p,hp⟩ := a.ob.drop i (a.sub i h.1)
    have ep : a.embed bc q ≤ p := by
      apply (a.embedJoin bc q).least
      rintro _ ⟨k,hk,m,rfl⟩
      apply hp k hk
      intro ki
      subst k
      exact m.elim (fun no => no h.1) n
    exact a.ob.no ⟨p,fun b hb => by
      by_cases bi : b = i
      · rw [bi]; exact tr h.2.1 ep
      · exact hp b hb bi⟩
  · intro h
    exact ⟨q.sub _ h,a.inc bc q i (a.sub _ (q.sub _ h)) (.inr h),
      fun j hj n => a.inc bc q j hj (.inl n)⟩

theorem embedCont (bc : BC D) : Preserves (a.embed bc) := by
  have mono : ∀ ⦃p q : Cube t⦄, p ≤ q → a.embed bc p ≤ a.embed bc q := by
    intro p q h
    apply (a.embedJoin bc p).least
    rintro _ ⟨i,hi,m,rfl⟩
    exact a.inc bc q i hi (m.imp_right (h i))
  refine ⟨mono,?_⟩
  intro I s x d l
  obtain ⟨xs,_,_,all⟩ := enumerate a.unique
  obtain ⟨i,e⟩ := FiniteRange.attained (xs := xs) (fun j => all (s j)) d l
  refine ⟨fun i => mono (l.up i),fun z h => ?_⟩
  rw [← e]
  exact h i

end Face
end Independent.WitnessCube
