import OmissionTwoBase

/-! The auxiliary count with two protected labels. Unlike general
requirements on inputs, these are stable when an unprotected label
wins on a pair and is fixed present and required to survive. -/
namespace Independent.OmissionTwo
open WitnessCube FiniteRange Spectrum

variable {A : Type} {v u : List A} {H : (A → Prop) → A → Prop}
  {s t : A → Prop} {G J : (A → Prop) → Prop} {x y z a b : A} {k n : Nat}

def Pairs (v : List A) (H : (A → Prop) → A → Prop) (G : (A → Prop) → Prop) :=
  ∀ i ∈ v, ∀ j ∈ v, i ≠ j → Zero (H (pair i j)) → G (pair i j)

def Anchors (v : List A) (H : (A → Prop) → A → Prop)
    (G : (A → Prop) → Prop) (a b : A) :=
  a ∈ v ∧ b ∈ v ∧ G (pair a b) ∧
    ∀ i ∈ v, Zero (H (one i)) → G (pair a i) ∨ G (pair b i)

structure Ready (v : List A) (H : (A → Prop) → A → Prop)
    (G : (A → Prop) → Prop) : Prop where
  up : Up G
  pairs : Pairs v H G
  marked : ∃ a b, Anchors v H G a b

def Demand (H : (A → Prop) → A → Prop) (G : (A → Prop) → Prop)
    (x : A) (s : A → Prop) := G (add x s) ∧ H (add x s) x

theorem demand_up (h : Valid v H) (g : Up G) (x : A) : Up (Demand H G x) := by
  intro s t e p
  have i : incl (add x s) (add x t) := add_sub (Or.inl rfl) (fun a ha => Or.inr (e a ha))
  exact ⟨g _ _ i p.1,h.inc _ _ i _ p.2⟩

theorem outside (nd : v.Nodup) (l : 2 < v.length) (a b : A) :
    ∃ x ∈ v, x ≠ a ∧ x ≠ b := by
  apply Classical.byContradiction
  intro bad
  have le := nd.length_le_of_subset (l₂ := [a,b]) (by
    intro i hi
    by_cases eq : i = a
    · simp [eq]
    have e : i = b := Classical.byContradiction (fun ne => bad ⟨i,hi,eq,ne⟩)
    simp [e])
  exact Nat.not_le_of_lt l le

theorem win_fires (h : Valid v H) (win : H (pair x y) x) (sy : s y) :
    H (add x s) x :=
  h.inc _ _ (pair_sub (Or.inl rfl) (Or.inr sy)) x win

section
variable [DecidableEq A]

theorem demand_pairs (nd : v.Nodup) (h : Valid v H) (hx : x ∈ v)
    (g : Up G) (p : Pairs v H G) : Pairs (v.erase x) (pos H x) (Demand H G x) := by
  intro i hi j hj d z
  have e : On (v.erase x) (pair i j) := pair_sub (s := fun a => a ∈ v.erase x) hi hj
  exact ⟨g _ _ (into_add _ _) (p i (List.erase_subset hi) j (List.erase_subset hj) d
      (h.back nd e z)),
    h.lift nd hx e ⟨i,j,.inl rfl,.inr rfl,d,z⟩⟩

theorem reanchor (nd : v.Nodup) (h : Valid v H) (hx : x ∈ v)
    (g : Up G) (p : Pairs v H G)
    (ha : a ∈ v.erase x) (hb : b ∈ v.erase x)
    (meet : G (pair x a)) (win : H (pair x b) x) :
    Ready (v.erase x) (pos H x) (Demand H G x) := by
  have sat {s : A → Prop} (ea : s a) : G (add x s) :=
    g (pair x a) (add x s) (pair_sub (Or.inl rfl) (Or.inr ea)) meet
  refine ⟨demand_up h g _,demand_pairs nd h hx g p,a,b,ha,hb,
    ⟨sat (.inl rfl),win_fires h win (.inr rfl)⟩,?_⟩
  intro i hi z
  by_cases w : H (pair x i) x
  · exact .inl ⟨sat (.inl rfl),win_fires h w (.inr rfl)⟩
  obtain ⟨ix,iv⟩ := nd.mem_erase_iff.mp hi
  have empty : Zero (H (pair x i)) :=
    h.miss_pair (s := pair x i) (.inl rfl) (.inr rfl) w (fun q => z i ⟨ix,q⟩)
  right
  exact ⟨g (pair x i) (add x (pair b i)) (pair_sub (Or.inl rfl) (Or.inr (.inr rfl)))
    (p x hx i iv ix.symm empty),win_fires h win (.inl rfl)⟩

theorem swap_in (nd : v.Nodup) (h : Valid v H) (hx : x ∈ v)
    (g : Up G) (p : Pairs v H G) (m : Anchors v H G a b)
    (xa : x ≠ a) (xb : x ≠ b) (hy : y ∈ v) (xy : x ≠ y)
    (win : H (pair x y) x) : Ready (v.erase x) (pos H x) (Demand H G x) := by
  obtain ⟨ha,hb,sat,ext⟩ := m
  have ea : a ∈ v.erase x := nd.mem_erase_iff.mpr ⟨xa.symm,ha⟩
  have eb : b ∈ v.erase x := nd.mem_erase_iff.mpr ⟨xb.symm,hb⟩
  have ey : y ∈ v.erase x := nd.mem_erase_iff.mpr ⟨xy.symm,hy⟩
  by_cases w : H (one x) x
  · have meet {s : A → Prop} (gs : G s) : Demand H G x s :=
      ⟨g _ _ (into_add _ _) gs,h.inc (one x) (add x s) (fun i hi => Or.inl hi) x w⟩
    refine ⟨demand_up h g _,demand_pairs nd h hx g p,a,b,ea,eb,meet sat,?_⟩
    intro i hi z
    have e : On (v.erase x) (one i) := by rintro j rfl; exact hi
    exact (ext i (List.erase_subset hi) (h.back nd e z)).imp meet meet
  rcases ext x hx (h.empty_one w) with ga | gb
  · exact reanchor nd h hx g p ea ey (pair_flip a x ▸ ga) win
  exact reanchor nd h hx g p eb ey (pair_flip b x ▸ gb) win

end

/-- If an input misses its requirement, it cannot contain two
unprotected labels when none wins a pair. -/
def Stops (v : List A) (H : (A → Prop) → A → Prop) (a b : A) :=
  ∀ i ∈ v, i ≠ a → i ≠ b → ∀ j ∈ v, i ≠ j → ¬ H (pair i j) i

theorem Stops.vanish (stop : Stops v H a b) (h : Valid v H)
    (hx : x ∈ v) (xa : x ≠ a) (xb : x ≠ b)
    (hy : y ∈ v) (ya : y ≠ a) (yb : y ≠ b) (d : x ≠ y) :
    Zero (H (pair x y)) := by
  have ny := stop y hy ya yb x hx d.symm
  rw [pair_flip y x] at ny
  exact h.miss_pair (s := pair x y) (.inl rfl) (.inr rfl) (stop x hx xa xb y hy d) ny

theorem two_away (sx : s x) (sy : s y) (sz : s z)
    (hx : x ∈ v) (hy : y ∈ v) (hz : z ∈ v)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) (a : A) :
    ∃ i j, i ∈ v ∧ j ∈ v ∧ s i ∧ s j ∧ i ≠ a ∧ j ≠ a ∧ i ≠ j := by
  by_cases xa : x = a
  · subst a
    exact ⟨y,z,hy,hz,sy,sz,xy.symm,zx,zy.symm⟩
  by_cases ya : y = a
  · subst a
    exact ⟨x,z,hx,hz,sx,sz,xy,zy,zx.symm⟩
  exact ⟨x,y,hx,hy,sx,sy,xa,ya,xy⟩

def reset (H : (A → Prop) → A → Prop) (G : (A → Prop) → Prop)
    (s : A → Prop) (i : A) := G s ∧ H s i

theorem Stops.reset_valid (stop : Stops v H a b) (h : Valid v H)
    (g : Up G) (p : Pairs v H G) (meet : G (pair a b)) :
    Valid v (reset H G) where
  sub s i w := h.sub _ _ w.2
  inc s t e i w := ⟨g s t e w.1,h.inc s t e i w.2⟩
  cap s x y hx hy d sx sy nx ny z hz sz zx zy := by
    have gs : G s := by
      have enough {i j : A} (hi : i ∈ v) (hj : j ∈ v) (si : s i) (sj : s j)
          (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (jb : j ≠ b) (ne : i ≠ j) :
          G s := g _ _ (pair_sub si sj) (p i hi j hj ne
            (stop.vanish h hi ia ib hj ja jb ne))
      by_cases sa : s a
      · by_cases sb : s b
        · exact g _ _ (pair_sub sa sb) meet
        obtain ⟨i,j,hi,hj,si,sj,ia,ja,ne⟩ := two_away sx sy sz hx hy hz d zx zy a
        exact enough hi hj si sj ia (fun e => sb (e ▸ si)) ja (fun e => sb (e ▸ sj)) ne
      obtain ⟨i,j,hi,hj,si,sj,ib,jb,ne⟩ := two_away sx sy sz hx hy hz d zx zy b
      exact enough hi hj si sj (fun e => sa (e ▸ si)) ib (fun e => sa (e ▸ sj)) jb ne
    exact ⟨gs,h.cap s x y hx hy d sx sy (fun w => nx ⟨gs,w⟩)
      (fun w => ny ⟨gs,w⟩) z hz sz zx zy⟩

theorem Stops.finish (stop : Stops v H a b) (basic : Basic A n)
    (nd : v.Nodup) (size : v.length ≤ n) (len : v.length = k+1+2)
    (h : Valid v H) (g : Up G) (p : Pairs v H G)
    (m : Anchors v H G a b) : Many v H G (k+1) := by
  obtain ⟨ha,hb,meet,extend⟩ := m
  by_cases emp : ∃ i ∈ v, ∃ j ∈ v, i ≠ j ∧ Zero (H (pair i j))
  · obtain ⟨i,hi,j,hj,ij,z⟩ := emp
    intro rows cov
    apply basic v (reset H G) _ nd size len (stop.reset_valid h g p meet) rows
    intro s sv _
    by_cases gs : G s
    · have e : reset H G s = H s := by funext i; simp [reset,gs]
      rw [e]
      exact cov s sv gs
    have e : reset H G s = H (pair i j) := by
      funext r
      simp [reset,gs,z r]
    rw [e]
    exact cov _ (pair_sub (s := fun a => a ∈ v) hi hj) (p i hi j hj ij z)
  obtain ⟨x,hx,xa,xb⟩ := outside nd (by omega) a b
  have ex (i : A) (hi : i ∈ v) (ia : i ≠ a) (ib : i ≠ b) : i = x :=
    Classical.byContradiction fun ix =>
      emp ⟨i,hi,x,hx,ix,stop.vanish h hi ia ib hx xa xb ix⟩
  have sub : v ⊆ [a,b,x] := by
    intro i hi
    by_cases ia : i = a
    · simp [ia]
    by_cases ib : i = b
    · simp [ib]
    simp [ex i hi ia ib]
  have le := nd.length_le_of_subset sub
  simp only [List.length_cons,List.length_nil] at le
  have kz : k = 0 := by omega
  subst k
  have ab : a ≠ b := by
    intro eq
    obtain ⟨i,hi,ia,ix⟩ := outside nd (by omega) a x
    exact ix (ex i hi ia (eq ▸ ia))
  have one_empty : Zero (H (one x)) := h.empty_one (fun w =>
    stop x hx xa xb a ha xa (h.inc (one x) (pair x a) (fun i hi => Or.inl hi) x w))
  have wins (i : A) (hi : i ∈ v) (xi : x ≠ i) : H (pair x i) i :=
    Classical.byContradiction fun no =>
      emp ⟨x,hx,i,hi,xi,h.miss_pair (s := pair x i) (.inl rfl) (.inr rfl)
        (stop x hx xa xb i hi xi) no⟩
  let top (i : A) := i ∈ v
  have full : G top := g _ _ (pair_sub ha hb) meet
  have keeps (i : A) (hi : i ∈ v) (xi : x ≠ i) : H top i :=
    h.inc _ _ (pair_sub hx hi) i (wins i hi xi)
  rcases extend x hx one_empty with ga|gb
  · apply Many.two (s := pair a x) (t := top)
      (pair_sub ha hx) (fun _ hi => hi) ga full
    intro e
    exact (h.sub (pair a x) b (e.symm ▸ keeps b hb xb)).elim ab.symm xb.symm
  apply Many.two (s := pair b x) (t := top)
    (pair_sub hb hx) (fun _ hi => hi) gb full
  intro e
  exact (h.sub (pair b x) a (e.symm ▸ keeps a ha xa)).elim ab xa.symm

/-- Two protected labels give a sharp count under the unrestricted
theorem through this dimension. The positive and negative branches
preserve the requirement and their outputs separate at x. -/
theorem guarded (basic : Basic A n) (nd : v.Nodup)
    (size : v.length ≤ n) (len : v.length = k+2) (h : Valid v H)
    (r : Ready v H G) : Many v H G k := by
  classical
  induction k generalizing v H G with
  | zero =>
    obtain ⟨a,b,ha,hb,m,_⟩ := r.marked
    exact Many.start (pair_sub (s := fun i => i ∈ v) ha hb) m
  | succ k ih =>
    obtain ⟨a,b,m⟩ := r.marked
    by_cases stop : Stops v H a b
    · exact stop.finish basic nd size len h r.up r.pairs m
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
    exact Many.split h nd hx
      (ih (nd.erase _) le small (h.restrict List.erase_subset) ready)
      (ih (nd.erase _) le small (h.project nd x) (swap_in nd h hx r.up r.pairs m xa xb hy xy win))
      (fun _ _ h => h) (fun _ _ h => h)

end Independent.OmissionTwo
