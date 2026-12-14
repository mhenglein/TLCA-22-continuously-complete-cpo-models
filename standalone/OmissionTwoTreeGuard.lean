import OmissionTwoTree

/-! The protected-label and deletion steps for forced questions. -/
namespace Independent.OmissionTwo
open WitnessCube FiniteRange Spectrum

variable {A : Type} {v u : List A} {H K : (A → Prop) → A → Prop}
  {s t : A → Prop} {G J F : (A → Prop) → Prop} {x y z a b : A} {k n : Nat}

def Trees (A : Type) (n : Nat) :=
  ∀ (v : List A) (H : (A → Prop) → A → Prop) (k : Nat), v.Nodup →
    v.length ≤ n → v.length = k+2 → Valid v H → Tree v H (fun _ => True) k

theorem Anchors.swap (m : Anchors v H G a b) : Anchors v H G b a :=
  ⟨m.2.1,m.1,pair_flip a b ▸ m.2.2.1,fun i hi z => (m.2.2.2 i hi z).symm⟩

theorem Stops.swap (p : Stops v H a b) : Stops v H b a :=
  fun i hi ib ia => p i hi ia ib

theorem Stops.full (h : Valid v H) (p : Pairs v H G)
    (m : Anchors v H G a b) (stop : Stops v H a b)
    (ok : ∀ i ∈ v, i ≠ a → i ≠ b → G (pair a i) ∧ G (pair b i))
    (hi : x ∈ v) (hj : y ∈ v) (ne : x ≠ y) : G (pair x y) := by
  have meet := m.2.2.1
  have first {i j} (jv : j ∈ v) (ij : i ≠ j) (e : i = a ∨ i = b) :
      G (pair i j) := by
    rcases e with rfl|rfl
    · by_cases t : j = b
      · exact t.symm ▸ meet
      exact (ok j jv ij.symm t).1
    by_cases t : j = a
    · rw [t,pair_flip]
      exact meet
    exact (ok j jv t ij.symm).2
  by_cases e : x = a ∨ x = b
  · exact first hj ne e
  by_cases f : y = a ∨ y = b
  · rw [pair_flip]
    exact first hi ne.symm f
  exact p x hi y hj ne (stop.vanish h hi (fun q => e (.inl q)) (fun q => e (.inr q))
    hj (fun q => f (.inl q)) (fun q => f (.inr q)) ne)

section
variable [DecidableEq A]

/-- At a missing pair a,x with x unprotected, ask a. In both branches
replace a by x among the two protected labels. -/
theorem Stops.missing (nd : v.Nodup) (h : Valid v H) (g : Up G)
    (p : Pairs v H G) (m : Anchors v H G a b) (stop : Stops v H a b)
    (hx : x ∈ v) (xa : x ≠ a) (xb : x ≠ b) (bad : ¬G (pair a x)) :
    a ∈ v ∧ Ready (v.erase a) H G ∧ Ready (v.erase a) (pos H a) (Demand H G a) := by
  obtain ⟨ha,hb,sat,ext⟩ := m
  have ab : a ≠ b := by
    intro e
    apply bad
    apply g _ _ _ sat
    exact pair_sub (.inl rfl) (.inl e.symm)
  have nx := stop x hx xa xb a ha xa
  have zero : Zero (H (one x)) :=
    h.empty_one fun w => nx (h.inc (one x) (pair x a) (fun i hi => Or.inl hi) x w)
  rw [pair_flip x a] at nx
  have wa : H (pair a x) a := Classical.byContradiction fun na =>
    bad (p a ha x hx xa.symm (h.miss_pair (s := pair a x) (.inl rfl) (.inr rfl) na nx))
  have yes := (ext x hx zero).resolve_left bad
  have be := nd.mem_erase_iff.mpr ⟨ab.symm,hb⟩
  have xe := nd.mem_erase_iff.mpr ⟨xa,hx⟩
  refine ⟨ha,⟨g,fun i hi j hj => p i (List.erase_subset hi) j (List.erase_subset hj),
    b,x,be,xe,yes,?_⟩,reanchor nd h ha g p be xe sat wa⟩
  intro i hi _
  obtain ⟨ia,iv⟩ := nd.mem_erase_iff.mp hi
  by_cases eq : i = b
  · rw [eq]
    exact .inr (pair_flip b x ▸ yes)
  by_cases eq' : i = x
  · exact .inl (eq'.symm ▸ yes)
  exact .inr (p x hx i iv (Ne.symm eq') (stop.vanish h hx xa xb iv ia eq (Ne.symm eq')))

end

/-- Two protected labels give a sharp count under the unrestricted
tree theorem through this dimension. The positive and negative branches
preserve the requirement and their outputs separate at x. -/
theorem tree_guarded (basic : Trees A n) (nd : v.Nodup)
    (size : v.length ≤ n) (len : v.length = k+2) (h : Valid v H)
    (r : Ready v H G) : Tree v H G k := by
  classical
  induction k generalizing v H G with
  | zero =>
    obtain ⟨a,b,ha,hb,m,_⟩ := r.marked
    exact Tree.start (pair_sub (s := fun i => i ∈ v) ha hb) m
  | succ k ih =>
    obtain ⟨a,b,m⟩ := r.marked
    by_cases stop : Stops v H a b
    · by_cases ok : ∀ i ∈ v, i ≠ a → i ≠ b → G (pair a i) ∧ G (pair b i)
      · have f := (basic v H _ nd size len h).fill h v nd (List.Subset.refl _) (by omega)
          (fun _ _ _ _ _ _ _ => trivial)
        apply f.weaken
        rintro s sv ⟨_,x,y,_,_,sx,sy,ne⟩
        exact r.up _ _ (pair_sub sx sy)
          (stop.full h r.pairs m ok (sv x sx) (sv y sy) ne)
      obtain ⟨i,hi,ia,ib,fail⟩ : ∃ i ∈ v, i ≠ a ∧ i ≠ b ∧
          (¬ G (pair a i) ∨ ¬ G (pair b i)) := by
        apply Classical.byContradiction
        exact fun no => ok fun i hi ia ib =>
          ⟨Classical.byContradiction fun ng => no ⟨i,hi,ia,ib,.inl ng⟩,
           Classical.byContradiction fun ng => no ⟨i,hi,ia,ib,.inr ng⟩⟩
      obtain ⟨x,hx,neg,pres⟩ : ∃ x ∈ v, Ready (v.erase x) H G ∧
          Ready (v.erase x) (pos H x) (Demand H G x) := by
        rcases fail with ng|ng
        · exact ⟨a,stop.missing nd h r.up r.pairs m hi ia ib ng⟩
        exact ⟨b,stop.swap.missing nd h r.up r.pairs m.swap hi ib ia ng⟩
      have small : (v.erase x).length = k+2 := by rw [List.length_erase_of_mem hx]; omega
      have le : (v.erase x).length ≤ n := by omega
      exact Tree.split nd hx
        (ih (nd.erase _) le small (h.restrict List.erase_subset) neg)
        (ih (nd.erase _) le small (h.project nd x) pres)
        (fun _ _ g => g) (fun _ _ g => g)
    obtain ⟨x,hx,xa,xb,y,hy,xy,win⟩ :
        ∃ x ∈ v, x ≠ a ∧ x ≠ b ∧ ∃ y ∈ v, x ≠ y ∧ H (pair x y) x := by
      apply Classical.byContradiction
      exact fun no => stop (fun i hi ia ib j hj ne w => no ⟨i,hi,ia,ib,j,hj,ne,w⟩)
    have small : (v.erase x).length = k+2 := by rw [List.length_erase_of_mem hx]; omega
    have le : (v.erase x).length ≤ n := by omega
    have ready : Ready (v.erase x) H G := by
      obtain ⟨ha,hb,meet,extend⟩ := m
      exact ⟨r.up,fun i hi j hj => r.pairs i (List.erase_subset hi) j (List.erase_subset hj),
        a,b,nd.mem_erase_iff.mpr ⟨xa.symm,ha⟩,nd.mem_erase_iff.mpr ⟨xb.symm,hb⟩,
        meet,fun i hi => extend i (List.erase_subset hi)⟩
    exact Tree.split nd hx
      (ih (nd.erase _) le small (h.restrict List.erase_subset) ready)
      (ih (nd.erase _) le small (h.project nd x) (swap_in nd h hx r.up r.pairs m xa xb hy xy win))
      (fun _ _ h => h) (fun _ _ h => h)

variable {B : A → Prop}

/-- Each outside trace can be counted separately by splitting on
the outside labels. At the last stage any two members of B serve
as anchors for the requirement to select at least two members. -/
theorem visible_tree (basic : Trees A n) (nd : v.Nodup) (size : v.length ≤ n)
    (len : v.length = k+2) (h : Valid v H) (vis : Visible v H B)
    (ha : a ∈ v) (hb : b ∈ v) (ba : B a) (bb : B b) (ab : a ≠ b) :
    Tree v H (TwoIn B) k := by
  classical
  induction k generalizing v H with
  | zero =>
    exact Tree.start (pair_sub (s := fun i => i ∈ v) ha hb) (twoIn_pair ba bb ab)
  | succ k ih =>
    by_cases ev : ∀ x ∈ v, B x
    · apply tree_guarded basic nd size len h
      refine ⟨twoIn_up _,fun i hi j hj d _ => twoIn_pair (ev i hi) (ev j hj) d,
        a,b,ha,hb,twoIn_pair ba bb ab,?_⟩
      intro i hi _
      by_cases ai : a = i
      · subst i
        exact .inr (twoIn_pair bb ba ab.symm)
      exact .inl (twoIn_pair ba (ev i hi) ai)
    obtain ⟨x,hx,bx⟩ : ∃ x ∈ v, ¬B x := by
      apply Classical.byContradiction
      exact fun no => ev fun i hi => Classical.byContradiction fun bi => no ⟨i,hi,bi⟩
    have l : (v.erase x).length = k+2 := by rw [List.length_erase_of_mem hx]; omega
    have m : (v.erase x).length ≤ n := by omega
    have ia : a ∈ v.erase x := nd.mem_erase_iff.mpr ⟨fun e => bx (e ▸ ba),ha⟩
    have ib : b ∈ v.erase x := nd.mem_erase_iff.mpr ⟨fun e => bx (e ▸ bb),hb⟩
    have neg : Visible (v.erase x) H B :=
      fun s sv ok i hi => vis s sv.down ok i (List.erase_subset hi)
    have posi : Visible (v.erase x) (pos H x) B := by
      intro s sv ok i hi si bi
      exact ⟨(nd.mem_erase_iff.mp hi).1,vis _ (sv.with hx)
        (twoIn_up _ _ _ (into_add _ _) ok) i (List.erase_subset hi) (Or.inr si) bi⟩
    apply Tree.split nd hx
      (ih (nd.erase x) m l (h.restrict List.erase_subset) neg ia ib)
      (ih (nd.erase x) m l (h.project nd x) posi ia ib) (fun _ _ e => e)
    intro s sv ok
    have more := twoIn_up _ _ _ (into_add x s) ok
    exact ⟨more,vis _ (sv.with hx) more x hx (Or.inl rfl) bx⟩

/-- Continue deleting active endpoints while at least one obstructing
empty pair can be kept. On the positive branch the two anchors are
a partner on an empty pair and an opponent beaten by the deleted label. -/
theorem tree_restricted (basic : Trees A n) (nd : v.Nodup) (size : v.length ≤ n)
    (len : v.length = k+2) (h : Valid v H) (bad : HasBad v H) :
    Tree v H (Eligible H) k := by
  classical
  induction k generalizing v with
  | zero =>
    obtain ⟨a,b,p⟩ := bad
    exact Tree.start (s := pair a b) (pair_sub p.left p.right)
      ⟨a,b,.inl rfl,.inr rfl,p.diff,p.empty⟩
  | succ k ih =>
    by_cases ex : ∃ x ∈ v, Removable v H x
    · obtain ⟨x,hx,⟨y,hy,w⟩,⟨a,ha,d,z⟩,i,j,b,xi,xj⟩ := ex
      have len' : (v.erase x).length = k+2 := by rw [List.length_erase_of_mem hx]; omega
      have le : (v.erase x).length ≤ n := by omega
      have bad' : HasBad (v.erase x) H :=
        ⟨i,j,nd.mem_erase_iff.mpr ⟨xi.symm,b.left⟩,nd.mem_erase_iff.mpr ⟨xj.symm,b.right⟩,
          b.diff,b.empty,fun t ht => b.lacks t (List.erase_subset ht)⟩
      have whole : Pairs v H (Eligible H) :=
        fun i _ j _ ne e => ⟨i,j,.inl rfl,.inr rfl,ne,e⟩
      have r := reanchor nd h hx (eligible_up H) whole
        (nd.mem_erase_iff.mpr ⟨d.symm,ha⟩) (nd.mem_erase_iff.mpr ⟨w.1.symm,hy⟩)
        (whole x hx a ha d z) w.kept
      exact Tree.split nd hx
        (ih (nd.erase x) le len' (h.restrict List.erase_subset) bad')
        (tree_guarded basic (nd.erase x) le len' (h.project nd x) r)
        (fun _ _ u => u) (fun _ _ u => u)
    obtain ⟨B,⟨a,b,ba,bb,ha,hb,d⟩,vis,ok⟩ := no_deletion h bad ex
    exact (visible_tree basic nd size len h vis ha hb ba bb d).weaken ok

end Independent.OmissionTwo
