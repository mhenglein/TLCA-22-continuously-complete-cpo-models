import OmissionTwoTreeOne

/-! In a rule with a unique winner per triple, two unavailable
positive subtrees constrain the winners on every triple containing
both labels. We use trees throughout, including after projections. -/
namespace Independent.OmissionTwo
open WitnessCube FiniteRange Spectrum

variable {A : Type} {v u : List A} {H K : (A → Prop) → A → Prop}
  {s t : A → Prop} {G J F : (A → Prop) → Prop} {x y z a b : A} {k n : Nat}

def triple (x y z : A) := add x (pair y z)

theorem tri12 (x y z : A) : triple x y z = triple y x z :=
  funext fun _ => propext or_left_comm

theorem tri23 (x y z : A) : triple x y z = triple x z y := by
  unfold triple
  rw [pair_flip y z]

theorem tri_sub (sx : s x) (sy : s y) (sz : s z) : incl (triple x y z) s :=
  add_sub sx (pair_sub sy sz)

def Unique (v : List A) (H : (A → Prop) → A → Prop) :=
  ∀ x ∈ v, ∀ y ∈ v, ∀ z ∈ v, x ≠ y → x ≠ z → y ≠ z →
    H (triple x y z) x → ¬H (triple x y z) y

theorem Unique.drop (h : Unique v H) (e : u ⊆ v) : Unique u H :=
  fun i hi j hj l hl => h i (e hi) j (e hj) l (e hl)

def With (v : List A) (H : (A → Prop) → A → Prop) (x y : A) :=
  ∃ z ∈ v, z ≠ x ∧ z ≠ y ∧ H (triple x y z) x

def Dead (v : List A) (H : (A → Prop) → A → Prop) (x y : A) :=
  ¬ With v H x y ∧ ¬ With v H y x

abbrev Viable (v : List A) (H : (A → Prop) → A → Prop) (k : Nat) (x : A) :=
  Tree v H (fun s => H s x) k

theorem Dead.outside (d : Dead v H x y) (h : Valid v H)
    (hx : x ∈ v) (hy : y ∈ v) (xy : x ≠ y) (hz : z ∈ v) (zx : z ≠ x) (zy : z ≠ y) :
    H (triple x y z) z := by
  have nx : ¬H (triple x y z) x := fun w => d.1 ⟨z,hz,zx,zy,w⟩
  have ny : ¬H (triple x y z) y := fun w => d.2 ⟨z,hz,zy,zx,tri12 x y z ▸ w⟩
  exact h.cap _ _ _ hx hy xy (.inl rfl) (.inr (.inl rfl)) nx ny z hz
    (.inr (.inr rfl)) zx zy

/-- Ask all members of u. A fixed set s is always included. -/
theorem ask_all (nd : u.Nodup) (e : u ⊆ v) (sv : On v s)
    (avoid : ∀ i ∈ u, ¬s i) (ok : ∀ t, On u t → G (fun i => s i ∨ t i))
    (vis : ∀ t, On u t → incl t (H (fun i => s i ∨ t i))) :
    Tree v H G u.length := by
  induction u generalizing G s with
  | nil =>
    exact .start (s := fun i => s i ∨ False) (fun i hi => hi.elim (sv i) False.elim)
      (ok _ (fun _ => False.elim))
  | cons x u ih =>
    obtain ⟨nx,du⟩ := List.nodup_cons.mp nd
    obtain ⟨hx,sub⟩ := List.cons_subset.mp e
    have onv {t} (o : On u t) : On (x :: u) t := fun i hi => List.mem_cons_of_mem x (o i hi)
    have withx {t} (o : On u t) : On (x :: u) (add x t) :=
      add_sub (s := t) (t := fun i => i ∈ x :: u) List.mem_cons_self (onv o)
    have eq (t) : (fun i => add x s i ∨ t i) = (fun i => s i ∨ add x t i) := by
      funext i
      apply propext
      simp only [add,or_assoc,or_left_comm]
    apply Tree.ask x hx
    · exact ih du sub sv (fun i hi => avoid i (List.mem_cons_of_mem x hi))
        (fun t tv => ⟨ok _ (onv tv),fun w =>
          w.elim (avoid x List.mem_cons_self) (fun p => nx (tv _ p))⟩)
        (fun t tv => vis _ (onv tv))
    apply ih du sub (s := add x s) (add_sub hx sv)
    · intro i hi mem
      exact mem.elim (fun p => nx (p ▸ hi)) (avoid i (List.mem_cons_of_mem x hi))
    · intro t tv
      rw [eq t]
      exact ⟨ok _ (withx tv),vis _ (withx tv) x (.inl rfl)⟩
    intro t tv
    rw [eq t]
    exact fun i ti => vis _ (withx tv) i (.inr ti)

theorem Dead.viable (d : Dead v H x y) (h : Valid v H) (nd : v.Nodup)
    (len : v.length = k+3) (hx : x ∈ v) (hy : y ∈ v) (xy : x ≠ y)
    (hz : z ∈ v) (zx : z ≠ x) (zy : z ≠ y) : Viable v H k z := by
  classical
  let u := ((v.erase x).erase y).erase z
  have dy := nd.mem_erase_iff.mpr ⟨xy.symm,hy⟩
  have dz := (nd.erase x).mem_erase_iff.mpr ⟨zy,nd.mem_erase_iff.mpr ⟨zx,hz⟩⟩
  have l : u.length = k := by
    unfold u
    rw [List.length_erase_of_mem dz,List.length_erase_of_mem dy,List.length_erase_of_mem hx]
    omega
  have sub (i) (hi : i ∈ u) : i ≠ z ∧ i ≠ y ∧ i ≠ x ∧ i ∈ v := by
    unfold u at hi
    rwa [((nd.erase x).erase y).mem_erase_iff,(nd.erase x).mem_erase_iff,nd.mem_erase_iff] at hi
  rw [← l]
  apply ask_all (((nd.erase x).erase y).erase z) (fun {i} hi => (sub i hi).2.2.2)
    (s := triple x y z) (tri_sub hx hy hz)
  · intro i hi mem
    obtain ⟨iz,iy,ix,_⟩ := sub i hi
    exact mem.elim ix (fun q => q.elim iy iz)
  · intro t _
    exact h.inc _ _ (fun _ m => Or.inl m) z (d.outside h hx hy xy hz zx zy)
  intro t tv i ti
  obtain ⟨_,iy,ix,iv⟩ := sub i (tv i ti)
  exact h.inc _ _ (tri_sub (.inl (.inl rfl)) (.inl (.inr (.inl rfl))) (.inr ti))
    i (d.outside h hx hy xy iv ix iy)

theorem Unique.zero (p : Unique v H) (h : Valid v H)
    (hx : x ∈ v) (hy : y ∈ v) (xy : x ≠ y) (hz : z ∈ v) (zx : z ≠ x) (zy : z ≠ y)
    (w : H (triple x y z) x) : Zero (pos H x (pair y z)) := by
  have ny := p x hx y hy z hz xy zx.symm zy.symm w
  have nz := p x hx z hz y hy zx.symm xy zy (tri23 x y z ▸ w)
  rw [← tri23 x y z] at nz
  intro i wi
  have mem : pair y z i := (h.sub _ _ wi.2).resolve_left wi.1
  have q : H (triple x y z) i := wi.2
  rcases mem with rfl|rfl
  · exact ny q
  exact nz q

/-- A failed root x must see each other label win with it unless
they already form a dead pair. -/
theorem must_win (basic : Trees A n) (nd : v.Nodup) (size : v.length ≤ n+1)
    (len : v.length = k+3) (h : Valid v H) (p : Unique v H)
    (hx : x ∈ v) (hy : y ∈ v) (xy : x ≠ y)
    (bad : ¬ Viable v H k x) (alive : ¬Dead v H x y) : With v H y x := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨z,hz,zx,zy,w⟩ : With v H x y := Classical.byContradiction fun t => alive ⟨t,no⟩
  have l : (v.erase x).length = k+2 := by rw [List.length_erase_of_mem hx]; omega
  apply bad
  have r : Bad (v.erase x) (pos H x) y z := by
    refine ⟨nd.mem_erase_iff.mpr ⟨xy.symm,hy⟩,nd.mem_erase_iff.mpr ⟨zx,hz⟩,
      zy.symm,p.zero h hx hy xy hz zx zy w,?_⟩
    intro i hi yi _
    obtain ⟨ix,iv⟩ := nd.mem_erase_iff.mp hi
    have a : H (triple x y i) y := yi.kept.2
    exact no ⟨i,iv,yi.1.symm,ix,tri12 x y i ▸ a⟩
  have q := tree_restricted basic (nd.erase x) (by omega) l (h.project nd x) ⟨y,z,r⟩
  exact q.place nd hx (fun _ sv g => h.lift nd hx sv g)

/-- At x, ask t next. The negative branch would follow by viability
after deletion. For the positive branch each of x,t has a partner. -/
theorem still_bad [DecidableEq A] (basic : Trees A n) (nd : v.Nodup)
    (size : v.length ≤ n+1) (len : v.length = k+1+3)
    (h : Valid v H) (p : Unique v H)
    (hx : x ∈ v) (hy : y ∈ v) (xy : x ≠ y)
    (bad : ¬Viable v H (k+1) x) (win : With v H x y) :
    ¬Viable (v.erase y) H k x := by
  intro neg
  obtain ⟨z,hz,zy,zx,wz⟩ :=
    must_win basic nd size len h p hx hy xy bad (fun d => d.1 win)
  obtain ⟨a,ha,ax,ay,wa⟩ := win
  let K := pos H x
  have l : (v.erase x).length = k+1+2 := by rw [List.length_erase_of_mem hx]; omega
  have ey := nd.mem_erase_iff.mpr ⟨xy.symm,hy⟩
  have l' : ((v.erase x).erase y).length = k+2 := by rw [List.length_erase_of_mem ey]; omega
  have hk := h.project nd x
  have dk := nd.erase x
  have whole : Pairs (v.erase x) K (Eligible K) :=
    fun i _ j _ ne e => ⟨i,j,.inl rfl,.inr rfl,ne,e⟩
  have ma := dk.mem_erase_iff.mpr ⟨ay,nd.mem_erase_iff.mpr ⟨ax,ha⟩⟩
  have mz := dk.mem_erase_iff.mpr ⟨zy,nd.mem_erase_iff.mpr ⟨zx,hz⟩⟩
  have winy : K (pair y z) y := ⟨xy.symm,show H (triple x y z) y from tri12 y x z ▸ wz⟩
  have anchor := reanchor dk hk ey (eligible_up K) whole ma mz
    ⟨y,a,.inl rfl,.inr rfl,ay.symm,p.zero h hx hy xy ha ax ay wa⟩ winy
  have posi := tree_guarded basic (dk.erase y) (by omega) l' (hk.project dk y) anchor
  apply bad
  apply Tree.ask y hy (neg.absent nd (fun _ _ w => w))
  have inter : Tree (v.erase x) K (fun s => Eligible K s ∧ K s y) k :=
    posi.place dk ey (fun _ _ p => p)
  exact inter.place nd hx (fun _ sv g => ⟨h.lift nd hx sv g.1,g.2.2⟩)

/-- With x and y fixed present, if no other label is a partner of
both, every remaining pair has a winner. Hitting one of the two
colors then forces either x or y. -/
theorem disjoint_roots (nd : v.Nodup) (len : v.length = k+3) (h : Valid v H)
    (hx : x ∈ v) (hy : y ∈ v) (xy : x ≠ y) (win : With v H x y)
    (apart : ∀ z ∈ v, z ≠ x → z ≠ y → With v H x z → ¬ With v H y z) :
    Viable v H k x ∨ Viable v H k y := by
  classical
  let u := (v.erase x).erase y
  let K := pos (pos H x) y
  let B (z : A) := H (triple x y z) x
  let C (z : A) := H (triple x y z) y
  have ey := nd.mem_erase_iff.mpr ⟨xy.symm,hy⟩
  have l : u.length = k+1 := by
    unfold u
    rw [List.length_erase_of_mem ey,List.length_erase_of_mem hx]
    omega
  have mem (i) (hi : i ∈ u) : i ≠ y ∧ i ≠ x ∧ i ∈ v := by
    unfold u at hi
    rwa [(nd.erase x).mem_erase_iff,nd.mem_erase_iff] at hi
  have both (i j) (hi : i ∈ u) (hj : j ∈ u) (ij : i ≠ j) :
      K (pair i j) i ∨ K (pair i j) j := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨iy,ix,iv⟩ := mem _ hi
    obtain ⟨jy,jx,jv⟩ := mem _ hj
    let r := add x (add y (pair i j))
    have ni : ¬H r i := fun w => bad (.inl ⟨iy,ix,w⟩)
    have nj : ¬H r j := fun w => bad (.inr ⟨jy,jx,w⟩)
    have nx : incl (triple x i j) r := tri_sub (.inl rfl)
      (.inr (.inr (.inl rfl))) (.inr (.inr (.inr rfl)))
    have ny : incl (triple y i j) r := into_add _ _
    have wx := h.cap (triple x i j) i j iv jv ij (.inr (.inl rfl)) (.inr (.inr rfl))
      (fun w => ni (h.inc _ _ nx _ w)) (fun w => nj (h.inc _ _ nx _ w))
      x hx (.inl rfl) ix.symm jx.symm
    have wy := h.cap (triple y i j) i j iv jv ij (.inr (.inl rfl)) (.inr (.inr rfl))
      (fun w => ni (h.inc _ _ ny _ w)) (fun w => nj (h.inc _ _ ny _ w))
      y hy (.inl rfl) iy.symm jy.symm
    exact apart i iv ix iy ⟨j,jv,jx,ij.symm,wx⟩ ⟨j,jv,jy,ij.symm,wy⟩
  have pairs : EveryPair u K := fun i hi j hj => both i j hi hj
  have hk : Valid u K := (h.project nd x).project (nd.erase x) y
  obtain ⟨z,hz,zx,zy,w⟩ := win
  have hit : ∃ z ∈ u, B z :=
    ⟨z,(nd.erase x).mem_erase_iff.mpr ⟨zy,nd.mem_erase_iff.mpr ⟨zx,hz⟩⟩,w⟩
  have cover : ∀ i ∈ u, ¬K (one i) i → B i ∨ C i := by
    intro i hi ni
    obtain ⟨iy,ix,iv⟩ := mem _ hi
    by_cases wx : B i
    · exact .inl wx
    right
    apply Classical.byContradiction
    intro wy
    exact ni ⟨iy,ix,h.cap (triple x y i) x y hx hy xy (.inl rfl) (.inr (.inl rfl))
      wx wy i iv (.inr (.inr rfl)) ix iy⟩
  have finish (a : A) (t : Tree u K (Hit (fun z => H (triple x y z) a)) k) :
      Viable v H k a := by
    have q : Tree (v.erase x) (pos H x) (fun s => H (add x s) a) k := by
      apply t.place (nd.erase x) ey
      rintro s _ ⟨i,si,w⟩
      exact h.inc _ _ (tri_sub (.inl rfl) (.inr (.inl rfl)) (.inr (.inr si))) _ w
    exact q.place nd hx (fun _ _ e => e)
  exact (either_hit ((nd.erase x).erase y) hk l pairs hit cover).imp (finish x) (finish y)

def Rooted (A : Type) (n : Nat) :=
  ∀ (v : List A) (H : (A → Prop) → A → Prop) (k : Nat), v.Nodup →
    v.length ≤ n → v.length = k+3 → Valid v H → Unique v H →
    ∀ x ∈ v, ∀ y ∈ v, x ≠ y → ¬Viable v H k x → ¬Viable v H k y → Dead v H x y

theorem rooted_step (basic : Trees A n) (prev : Rooted A n) : Rooted A (n+1) := by
  classical
  intro v H k nd size len h p x hx y hy xy nx ny
  apply Classical.byContradiction
  intro alive
  have wy := must_win basic nd size len h p hx hy xy nx alive
  have wx := must_win basic nd size len h p hy hx xy.symm ny (fun d => alive d.symm)
  apply (disjoint_roots nd len h hx hy xy wx _).elim nx ny
  intro z hz zx zy wxz wyz
  cases k with
  | zero =>
    obtain ⟨i,hi,_,_,wi⟩ := wx
    exact nx (.start (s := triple x y i) (tri_sub hx hy hi) wi)
  | succ k =>
    have sx := still_bad basic nd size len h p hx hz zx.symm nx wxz
    have sy := still_bad basic nd size len h p hy hz zy.symm ny wyz
    have l : (v.erase z).length = k+3 := by rw [List.length_erase_of_mem hz]; omega
    have d := prev (v.erase z) H k (nd.erase z) (by omega) l (h.restrict List.erase_subset)
      (p.drop List.erase_subset) x (nd.mem_erase_iff.mpr ⟨zx.symm,hx⟩)
      y (nd.mem_erase_iff.mpr ⟨zy.symm,hy⟩) xy sx sy
    obtain ⟨i,hi,ix,iy,wi⟩ := wx
    obtain ⟨j,hj,jy,jx,wj⟩ := wy
    have iz : i = z := Classical.byContradiction fun ne =>
      d.1 ⟨i,nd.mem_erase_iff.mpr ⟨ne,hi⟩,ix,iy,wi⟩
    have jz : j = z := Classical.byContradiction fun ne =>
      d.2 ⟨j,nd.mem_erase_iff.mpr ⟨ne,hj⟩,jy,jx,wj⟩
    subst i
    subst j
    exact p x hx y hy z hz xy zx.symm zy.symm wi (tri12 y x z ▸ wj)

end Independent.OmissionTwo
