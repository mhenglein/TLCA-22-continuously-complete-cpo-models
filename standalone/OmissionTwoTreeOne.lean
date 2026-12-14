import OmissionTwoTreeGuard

/-! With a survivor on each pair, two possible singleton
requirements can be resolved by asking about one color first. -/
namespace Independent.OmissionTwo
open WitnessCube FiniteRange Spectrum

variable {A : Type} {v u : List A} {H K : (A → Prop) → A → Prop}
  {s t : A → Prop} {G J F : (A → Prop) → Prop} {x y z a b : A} {k n : Nat}

variable {B C : A → Prop}

def EveryPair (v : List A) (H : (A → Prop) → A → Prop) :=
  ∀ i ∈ v, ∀ j ∈ v, i ≠ j → H (pair i j) i ∨ H (pair i j) j

theorem EveryPair.drop (pairs : EveryPair v H) (e : u ⊆ v) : EveryPair u H :=
  fun i hi j hj => pairs i (e hi) j (e hj)

def Hit (B s : A → Prop) := ∃ i, s i ∧ B i

theorem hit_up (B : A → Prop) : Up (Hit B) :=
  fun _ _ e ⟨i,si,b⟩ => ⟨i,e _ si,b⟩

structure Marked (v : List A) (H : (A → Prop) → A → Prop)
    (G : (A → Prop) → Prop) (B : A → Prop) : Prop where
  up : Up G
  some : ∃ i ∈ v, B i ∧ G (one i)
  inside : ∀ i ∈ v, B i → ¬ H (one i) i → G (one i)
  outside : ∀ i ∈ v, ¬ B i → ¬ H (one i) i →
    ∃ j ∈ v, B j ∧ H (pair i j) i ∧ G (pair i j)

section
variable [DecidableEq A]

theorem EveryPair.project (pairs : EveryPair v H) (nd : v.Nodup) (h : Valid v H) (x : A) :
    EveryPair (v.erase x) (pos H x) := by
  intro i hi j hj d
  have inc := h.inc (pair i j) _ (into_add x _)
  exact (pairs.drop List.erase_subset i hi j hj d).imp
    (fun w => ⟨(nd.mem_erase_iff.mp hi).1,inc i w⟩)
    (fun w => ⟨(nd.mem_erase_iff.mp hj).1,inc j w⟩)

theorem EveryPair.lift (pairs : EveryPair v H) (nd : v.Nodup) (hx : x ∈ v)
    (hi : y ∈ v.erase x) (ny : ¬ pos H x (one y) y) : H (add x (one y)) x := by
  obtain ⟨d,hv⟩ := nd.mem_erase_iff.mp hi
  exact (pairs x hx y hv d.symm).resolve_right fun w => ny ⟨d,w⟩

theorem projected_missing (nd : v.Nodup) (h : Valid v H) (hi : y ∈ v.erase x)
    (ny : ¬ pos H x (one y) y) : ¬H (one y) y :=
  fun w => ny ⟨(nd.mem_erase_iff.mp hi).1,h.inc _ _ (into_add x _) y w⟩

/-- If every empty singleton works, ask first about a singleton that
does not work (it is always retained), or about any winner of a pair. -/
theorem one_guard (nd : v.Nodup) (h : Valid v H) (len : v.length = k+1)
    (pairs : EveryPair v H) (g : Up G) (some : ∃ i ∈ v, G (one i))
    (empty : ∀ i ∈ v, ¬H (one i) i → G (one i)) : Tree v H G k := by
  classical
  induction k generalizing v H G with
  | zero =>
    obtain ⟨i,hi,gi⟩ := some
    exact .start (s := one i) (by rintro j rfl; exact hi) gi
  | succ k ih =>
    obtain ⟨x,hx,y,hy,d,gy,win⟩ :
        ∃ x ∈ v, ∃ y ∈ v, x ≠ y ∧ G (one y) ∧ H (pair x y) x := by
      obtain ⟨i,hi,gi⟩ := some
      obtain ⟨j,hj⟩ : ∃ j, j ∈ v.erase i :=
        List.exists_mem_of_length_pos (by rw [List.length_erase_of_mem hi]; omega)
      obtain ⟨ji,jv⟩ := nd.mem_erase_iff.mp hj
      by_cases w : H (pair j i) j
      · exact ⟨j,jv,i,hi,ji,gi,w⟩
      have wi := (pairs j jv i hi ji).resolve_left w
      rw [pair_flip j i] at wi
      exact ⟨i,hi,j,jv,ji.symm,empty j jv
        (fun p => w (h.inc (one j) (pair j i) (fun _ q => .inl q) j p)),wi⟩
    have l : (v.erase x).length = k+1 := by rw [List.length_erase_of_mem hx]; omega
    have ey := nd.mem_erase_iff.mpr ⟨d.symm,hy⟩
    apply Tree.split nd hx
      (ih (nd.erase x) (h.restrict List.erase_subset) l (pairs.drop List.erase_subset)
        g ⟨y,ey,gy⟩ (fun i hi => empty i (List.erase_subset hi)))
      (ih (nd.erase x) (h.project nd x) l (pairs.project nd h x) (demand_up h g x) _ _)
      (fun _ _ t => t) (fun _ _ t => t)
    · exact ⟨y,ey,g _ _ (into_add x _) gy,win⟩
    intro i hi ni
    exact ⟨g _ _ (into_add x _) (empty i (List.erase_subset hi)
      (projected_missing nd h hi ni)),pairs.lift nd hx hi ni⟩

/-- Outside the marked set an empty singleton may instead have a
marked partner which both satisfies the requirement and lets it win.
When querying that singleton, the remaining empty singletons force
its survival. Their partners do not need to be changed. -/
theorem marked_guard (nd : v.Nodup) (h : Valid v H) (len : v.length = k+1)
    (pairs : EveryPair v H) (m : Marked v H G B) : Tree v H G k := by
  classical
  induction k generalizing v H G with
  | zero =>
    obtain ⟨i,hi,_,gi⟩ := m.some
    exact .start (s := one i) (by rintro j rfl; exact hi) gi
  | succ k ih =>
    by_cases cover : ∀ i ∈ v, B i
    · obtain ⟨i,hi,_,gi⟩ := m.some
      exact one_guard nd h len pairs m.up ⟨i,hi,gi⟩ (fun j hj => m.inside j hj (cover j hj))
    obtain ⟨x,hx,bx⟩ : ∃ x ∈ v, ¬ B x := by
      apply Classical.byContradiction
      exact fun no => cover fun i hi => Classical.byContradiction fun bi => no ⟨i,hi,bi⟩
    have remain {i} (hi : i ∈ v) (bi : B i) : i ∈ v.erase x :=
      nd.mem_erase_iff.mpr ⟨fun e => bx (e ▸ bi),hi⟩
    have l : (v.erase x).length = k+1 := by rw [List.length_erase_of_mem hx]; omega
    have neg : Marked (v.erase x) H G B := by
      obtain ⟨i,hi,bi,gi⟩ := m.some
      refine ⟨m.up,⟨i,remain hi bi,bi,gi⟩,fun j hj => m.inside j (List.erase_subset hj),?_⟩
      intro j hj bj nj
      obtain ⟨a,ha,ba,wa,ga⟩ := m.outside j (List.erase_subset hj) bj nj
      exact ⟨a,remain ha ba,ba,wa,ga⟩
    have pres : Marked (v.erase x) (pos H x) (Demand H G x) B := by
      refine ⟨demand_up h m.up x,?_,?_,?_⟩
      · by_cases w : H (one x) x
        · obtain ⟨i,hi,bi,gi⟩ := m.some
          exact ⟨i,remain hi bi,bi,m.up _ _ (into_add x _) gi,
            h.inc (one x) _ (fun _ e => .inl e) x w⟩
        obtain ⟨i,hi,bi,wi,gi⟩ := m.outside x hx bx w
        exact ⟨i,remain hi bi,bi,gi,wi⟩
      · intro i hi bi ni
        exact ⟨m.up _ _ (into_add x _) (m.inside i (List.erase_subset hi) bi
          (projected_missing nd h hi ni)),pairs.lift nd hx hi ni⟩
      intro i hi bi ni
      obtain ⟨j,hj,bj,w,g⟩ := m.outside i (List.erase_subset hi) bi
        (projected_missing nd h hi ni)
      exact ⟨j,remain hj bj,bj,⟨(nd.mem_erase_iff.mp hi).1,
        h.inc _ _ (into_add x _) _ w⟩,m.up _ _ (into_add x _) g,
        win_fires h (pairs.lift nd hx hi ni) (.inl rfl)⟩
    exact Tree.split nd hx
      (ih (nd.erase x) (h.restrict List.erase_subset) l (pairs.drop List.erase_subset) neg)
      (ih (nd.erase x) (h.project nd x) l (pairs.project nd h x) pres)
      (fun _ _ t => t) (fun _ _ t => t)

end
theorem hit_marked (hb : ∃ i ∈ v, B i)
    (reach : ∀ i ∈ v, ¬B i → ¬ H (one i) i → ∃ j ∈ v, B j ∧ H (pair i j) i) :
    Marked v H (Hit B) B := by
  obtain ⟨a,ha,ba⟩ := hb
  refine ⟨hit_up _,⟨a,ha,ba,a,rfl,ba⟩,fun i _ bi _ => ⟨i,rfl,bi⟩,?_⟩
  intro i hi bi ni
  obtain ⟨j,hj,bj,w⟩ := reach i hi bi ni
  exact ⟨j,hj,bj,w,j,.inr rfl,bj⟩

/-- Of two possible requirements that together cover all empty
singletons, at least one can be met at every leaf. -/
theorem either_hit (nd : v.Nodup) (h : Valid v H) (len : v.length = k+1)
    (pairs : EveryPair v H) (hb : ∃ i ∈ v, B i)
    (cover : ∀ i ∈ v, ¬H (one i) i → B i ∨ C i) :
    Tree v H (Hit B) k ∨ Tree v H (Hit C) k := by
  classical
  by_cases reach : ∀ i ∈ v, ¬B i → ¬ H (one i) i → ∃ j ∈ v, B j ∧ H (pair i j) i
  · exact .inl (marked_guard nd h len pairs (hit_marked hb reach))
  obtain ⟨i,hi,bi,ni,no⟩ : ∃ i ∈ v, ¬B i ∧ ¬ H (one i) i ∧
      ¬ ∃ j ∈ v, B j ∧ H (pair i j) i := by
    apply Classical.byContradiction
    exact fun bad => reach fun i hi bi ni => Classical.byContradiction fun no =>
      bad ⟨i,hi,bi,ni,no⟩
  have ci := (cover i hi ni).resolve_left bi
  right
  apply marked_guard nd h len pairs (hit_marked ⟨i,hi,ci⟩ _)
  intro j hj cj nj
  have bj := (cover j hj nj).resolve_right cj
  have win := (pairs i hi j hj (fun e => bi (e.symm ▸ bj))).resolve_left
    (fun w => no ⟨j,hj,bj,w⟩)
  exact ⟨i,hi,ci,pair_flip i j ▸ win⟩

end Independent.OmissionTwo
