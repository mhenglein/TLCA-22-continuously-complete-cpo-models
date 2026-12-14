import OmissionTwoGuard

/-! The first branch of the dichotomy. If an empty pair lacks a common
victim, inputs containing empty pairs already suffice. -/
namespace Independent.OmissionTwo
open WitnessCube FiniteRange Spectrum

variable {A : Type} {v u : List A} {H : (A → Prop) → A → Prop}
  {s t : A → Prop} {G J : (A → Prop) → Prop} {x y z a b : A} {k n : Nat}

def Beat (H : (A → Prop) → A → Prop) (x y : A) :=
  x ≠ y ∧ ∃ h : ∃ i, H (pair x y) i, Classical.choose h = x

theorem Beat.kept (w : Beat H x y) : H (pair x y) x := by
  obtain ⟨_,h,e⟩ := w
  exact Eq.mp (congrArg (H (pair x y)) e) (Classical.choose_spec h)

theorem Beat.asym (w : Beat H x y) (r : Beat H y x) : False := by
  obtain ⟨d,m,e⟩ := w
  unfold Beat at r
  rw [pair_flip y x] at r
  obtain ⟨_,t,f⟩ := r
  exact d (e.symm.trans f)

theorem Beat.force (w : Beat H x y) (h : Valid v H) (sx : s x) (sy : s y) : H s x :=
  h.inc _ _ (pair_sub sx sy) x w.kept

theorem play (h : Valid v H) (d : x ≠ y) :
    Beat H x y ∨ Beat H y x ∨ Zero (H (pair x y)) := by
  by_cases e : ∃ i, H (pair x y) i
  · rcases h.sub _ _ (Classical.choose_spec e) with p|p
    · exact .inl ⟨d,e,p⟩
    right; left
    unfold Beat
    rw [pair_flip y x]
    exact ⟨d.symm,e,p⟩
  exact .inr (.inr fun i hi => e ⟨i,hi⟩)

def Active (v : List A) (H : (A → Prop) → A → Prop) (x : A) :=
  ∃ y ∈ v, Beat H x y

def Incident (v : List A) (H : (A → Prop) → A → Prop) (x : A) :=
  ∃ y ∈ v, x ≠ y ∧ Zero (H (pair x y))

structure Bad (v : List A) (H : (A → Prop) → A → Prop) (a b : A) : Prop where
  left : a ∈ v
  right : b ∈ v
  diff : a ≠ b
  empty : Zero (H (pair a b))
  lacks : ∀ z ∈ v, Beat H a z → ¬Beat H b z

def HasBad (v : List A) (H : (A → Prop) → A → Prop) := ∃ a b, Bad v H a b

def Removable (v : List A) (H : (A → Prop) → A → Prop) (x : A) :=
  Active v H x ∧ Incident v H x ∧ ∃ i j, Bad v H i j ∧ x ≠ i ∧ x ≠ j

variable {B : A → Prop}

def TwoIn (B s : A → Prop) :=
  ∃ i j, B i ∧ B j ∧ s i ∧ s j ∧ i ≠ j

def Visible (v : List A) (H : (A → Prop) → A → Prop) (B : A → Prop) :=
  ∀ s, On v s → TwoIn B s → ∀ i ∈ v, s i → ¬B i → H s i

theorem twoIn_up (B : A → Prop) : Up (TwoIn B) := by
  rintro s t e ⟨i,j,bi,bj,si,sj,d⟩
  exact ⟨i,j,bi,bj,e _ si,e _ sj,d⟩

theorem twoIn_pair (ba : B a) (bb : B b) (ab : a ≠ b) : TwoIn B (pair a b) :=
  ⟨a,b,ba,bb,.inl rfl,.inr rfl,ab⟩

/-- Each outside trace can be counted separately by splitting on
the outside labels. At the last stage any two members of B serve
as anchors for the requirement to select at least two members. -/
theorem visible_bound (basic : Basic A n) (nd : v.Nodup) (size : v.length ≤ n)
    (len : v.length = k+2) (h : Valid v H) (vis : Visible v H B)
    (ha : a ∈ v) (hb : b ∈ v) (ba : B a) (bb : B b) (ab : a ≠ b) :
    Many v H (TwoIn B) k := by
  classical
  induction k generalizing v H with
  | zero =>
    exact Many.start (pair_sub (s := fun i => i ∈ v) ha hb) (twoIn_pair ba bb ab)
  | succ k ih =>
    by_cases ev : ∀ x ∈ v, B x
    · apply guarded basic nd size len h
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
    apply Many.split h nd hx
      (ih (nd.erase x) m l (h.restrict List.erase_subset) neg ia ib)
      (ih (nd.erase x) m l (h.project nd x) posi ia ib) (fun _ _ e => e)
    intro s sv ok
    have more := twoIn_up _ _ _ (into_add x s) ok
    exact ⟨more,vis _ (sv.with hx) more x hx (Or.inl rfl) bx⟩

theorem inactive_edge (h : Valid v H) (ha : a ∈ v) (hb : b ∈ v)
    (ia : ¬Active v H a) (ib : ¬Active v H b) (d : a ≠ b) : Bad v H a b :=
  ⟨ha,hb,d,((play h d).resolve_left fun w => ia ⟨b,hb,w⟩).resolve_left
    (fun w => ib ⟨a,ha,w⟩),fun z hz w => (ia ⟨z,hz,w⟩).elim⟩

theorem Bad.unique (bad : Bad v H a b) (h : Valid v H)
    (only : ∀ i ∈ v, i ≠ a → i ≠ b → ¬Incident v H i) : Visible v H (pair a b) := by
  rintro s sv ⟨i,j,pi,pj,si,sj,d⟩ z hz sz nz
  have both : s a ∧ s b := by
    rcases pi with rfl|rfl <;> rcases pj with e|e <;> subst j
    · exact (d rfl).elim
    · exact ⟨si,sj⟩
    · exact ⟨sj,si⟩
    · exact (d rfl).elim
  have za : z ≠ a := fun e => nz (.inl e)
  have zb : z ≠ b := fun e => nz (.inr e)
  have miss := only z hz za zb
  rcases play h za with w|w|p
  · exact w.force h sz both.1
  · rcases play h zb with r|r|q
    · exact r.force h sz both.2
    · exact (bad.lacks z hz w r).elim
    exact (miss ⟨b,bad.right,zb,q⟩).elim
  exact (miss ⟨a,bad.left,za,p⟩).elim

theorem no_deletion (h : Valid v H) (bad : HasBad v H)
    (stop : ¬∃ x ∈ v, Removable v H x) :
    ∃ B : A → Prop, TwoIn B (fun i => i ∈ v) ∧ Visible v H B ∧
      ∀ s, On v s → TwoIn B s → Eligible H s := by
  classical
  by_cases two : ∃ a ∈ v, ∃ b ∈ v, a ≠ b ∧ ¬Active v H a ∧ ¬Active v H b
  · obtain ⟨a,ha,b,hb,d,ia,ib⟩ := two
    have keep := inactive_edge h ha hb ia ib d
    refine ⟨fun i => ¬Active v H i,⟨a,b,ia,ib,ha,hb,d⟩,?_,?_⟩
    · rintro s sv ⟨i,j,ii,_,si,_,_⟩ z hz sz act
      have az := Classical.byContradiction act
      have ne : z ≠ i := fun e => ii (e ▸ az)
      rcases play h ne with w|w|p
      · exact w.force h sz si
      · exact (ii ⟨z,hz,w⟩).elim
      exact (stop ⟨z,hz,az,⟨i,sv _ si,ne,p⟩,a,b,keep,
        fun e => ia (e ▸ az),fun e => ib (e ▸ az)⟩).elim
    rintro s sv ⟨i,j,ii,ij,si,sj,ne⟩
    exact ⟨i,j,si,sj,ne,(inactive_edge h (sv _ si) (sv _ sj) ii ij ne).empty⟩
  obtain ⟨a,b,p,keep⟩ : ∃ a b, Bad v H a b ∧
      ∀ i ∈ v, i ≠ a → i ≠ b → Incident v H i → Active v H i := by
    by_cases some : ∃ a ∈ v, Incident v H a ∧ ¬Active v H a
    · obtain ⟨a,ha,⟨b,hb,d,z⟩,no⟩ := some
      refine ⟨a,b,⟨ha,hb,d,z,fun i hi w => (no ⟨i,hi,w⟩).elim⟩,?_⟩
      exact fun i hi ia _ _ => Classical.byContradiction fun ni =>
        two ⟨i,hi,a,ha,ia,ni,no⟩
    obtain ⟨a,b,p⟩ := bad
    exact ⟨a,b,p,fun i hi _ _ inc => Classical.byContradiction fun ni =>
      some ⟨i,hi,inc,ni⟩⟩
  refine ⟨pair a b,⟨a,b,.inl rfl,.inr rfl,p.left,p.right,p.diff⟩,p.unique h ?_,?_⟩
  · exact fun i hi ia ib inc =>
      stop ⟨i,hi,keep i hi ia ib inc,inc,a,b,p,ia,ib⟩
  rintro s _ ⟨i,j,pi,pj,si,sj,d⟩
  apply eligible_up H (pair a b) s _ ⟨a,b,.inl rfl,.inr rfl,p.diff,p.empty⟩
  rcases pi with rfl|rfl <;> rcases pj with e|e <;> subst j
  · exact (d rfl).elim
  · exact pair_sub si sj
  · exact pair_sub sj si
  exact (d rfl).elim

/-- Continue deleting active endpoints while at least one obstructing
empty pair can be kept. On the positive branch the two anchors are
a partner on an empty pair and an opponent beaten by the deleted label. -/
theorem restricted (basic : Basic A n) (nd : v.Nodup) (size : v.length ≤ n)
    (len : v.length = k+2) (h : Valid v H) (bad : HasBad v H) :
    Many v H (Eligible H) k := by
  classical
  induction k generalizing v with
  | zero =>
    obtain ⟨a,b,p⟩ := bad
    exact Many.start (s := pair a b) (pair_sub p.left p.right)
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
      exact Many.split h nd hx
        (ih (nd.erase x) le len' (h.restrict List.erase_subset) bad')
        (guarded basic (nd.erase x) le len' (h.project nd x) r)
        (fun _ _ u => u) (fun _ _ u => u)
    obtain ⟨B,⟨a,b,ba,bb,ha,hb,d⟩,vis,ok⟩ := no_deletion h bad ex
    exact (visible_bound basic nd size len h vis ha hb ba bb d).weaken ok

end Independent.OmissionTwo
