import OmissionRank

/-! One chosen survivor per (d+1)-set suffices for the unrestricted question.
The hard direction changes the ground set. A single full packet of fresh
labels decodes all old survivors. The number of exceptional patterns is
bounded separately. There are no matching or boundary hypotheses here. -/
namespace Independent.OmissionWinners
open OmissionRank WitnessCube FiniteRange Spectrum
variable {A B C : Type} {m k n d p : Nat}

/-- A list witnesses size. The following choice is on predicates, so does
not depend on the enumeration of a set. -/
def Size (X : A → Prop) (n : Nat) :=
  ∃ l : List A, l.Nodup ∧ l.length = n ∧ ∀ i, i ∈ l ↔ X i

abbrev Table (A : Type) (d : Nat) :=
  ∀ (E : A → Prop), Size E (d+1) → {i // E i}

def live (w : Table A d) (X : A → Prop) (i : A) :=
  ∃ E, ∃ h : Size E (d+1), (∀ j, E j → X j) ∧ (w E h).val = i

theorem live.sub {w : Table A d} {X : A → Prop} {i : A} (h : live w X i) : X i := by
  obtain ⟨E,sz,sub,rfl⟩ := h
  exact sub _ (w E sz).property

/-- The list covers all outputs, including the empty output. -/
def Single := ∀ (A : Type) (g : List A), g.Nodup → (∀ i, i ∈ g) →
  ∀ k d, 2 ≤ k → g.length = d+k → ∀ (w : Table A d) (rows : List (A → Prop)),
    (∀ X, live w X ∈ rows) → 2^k ≤ rows.length

theorem size_of_list {t : List A} (nd : t.Nodup) (l : t.length = n) :
    Size (fun i => i ∈ t) n :=
  ⟨t,nd,l,fun _ => Iff.rfl⟩

theorem map_distinct {t : List A} {f : A → B}
    (nd : t.Nodup) (inj : ∀ i j, f i = f j → i = j) :
    (t.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (inj _ _ e)) nd)

theorem listed (g : List A) (nd : g.Nodup) (all : ∀ i, i ∈ g) (X : A → Prop) :
    ∃ t : List A, t.Nodup ∧ ∀ i, i ∈ t ↔ X i := by
  classical
  refine ⟨g.filter (fun x => decide (X x)),List.filter_sublist.nodup nd,?_⟩
  intro i
  simp [all i]

theorem live_some {g : List A} (nd : g.Nodup) (all : ∀ i, i ∈ g)
    (sz : g.length = d+k) (w : Table A d) (X : A → Prop)
    (t : List A) (len : t.length < k) (sub : ∀ i, ¬ X i → i ∈ t) :
    ∃ i, live w X i := by
  obtain ⟨l,dl,hl⟩ := listed g nd all X
  have le := nd.length_le_of_subset (l₂ := l ++ t) (by
    intro i _
    by_cases h : X i
    · exact List.mem_append.mpr (.inl ((hl i).mpr h))
    exact List.mem_append.mpr (.inr (sub i h)))
  rw [List.length_append] at le
  have bound : d+1 ≤ l.length := by omega
  have sm := size_of_list ((List.take_sublist (d+1) l).nodup dl)
    (List.length_take.trans (Nat.min_eq_left bound))
  exact ⟨_,_,sm,fun i hi => (hl i).mp (List.take_subset _ _ hi),rfl⟩

noncomputable def column {g : List A} (r : 2 ≤ g.length) (Y : A → Prop) :
    Family.Subset g.length := by
  classical
  exact if h : ∃ i, Y (g.get i) then
    ⟨fun i => ¬Y (g.get i),fun _ _ => List.mem_finRange _,by
      obtain ⟨i,hi⟩ := h
      exact ⟨i,List.mem_finRange _,fun no => no hi⟩⟩
  else Family.blank r

theorem column_has {g : List A} {r : 2 ≤ g.length} {Y : A → Prop}
    (h : ∃ i, Y (g.get i)) (i : Fin g.length) :
    (column r Y).has i ↔ ¬Y (g.get i) := by
  rw [column,dite_eq_left h]

/-- The easy implication, by complementation on short inputs. -/
theorem of_all (h : AllRanks) : Single := by
  classical
  intro A g nd full k d hk len w rows cov
  have kg : k ≤ g.length := by omega
  let r := Nat.le_trans hk kg
  let G := skeleton hk kg
  let X (x : G.Input) (i : A) := ¬ ∃ j, x.val.has j ∧ g.get j = i
  have pos (x : G.Input) : ∃ i, live w (X x) (g.get i) := by
    obtain ⟨t,_,lt,sub⟩ := x.property
    have short : (t.map g.get).length < k := by simpa using lt
    obtain ⟨a,ha⟩ := live_some nd full len w (X x) (t.map g.get) short (by
      intro i hi
      obtain ⟨j,hj,e⟩ := Classical.byContradiction hi
      exact List.mem_map.mpr ⟨_,sub _ hj,e⟩)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (full a)
    exact ⟨_,ha⟩
  let C : G.Assignment := {
    value := fun x => column r (live w (X x))
    extensive := by
      intro x i hi
      exact (column_has (pos x) i).mpr fun li => li.sub ⟨i,hi,rfl⟩
    inc := by
      intro x y sub i hi
      apply (column_has (pos y) i).mpr
      rintro ⟨E,sz,equ,wi⟩
      apply (column_has (pos x) i).mp hi
      refine ⟨E,sz,fun j hj => ?_,wi⟩
      rintro ⟨a,ha,e⟩
      exact equ j hj ⟨a,sub _ ha,e⟩ }
  let z := live w (fun _ => False)
  let cs := (rows.erase z).map (column (g := g) r)
  have ge := h k g.length hk kg cs.length (by
    refine ⟨C,cs,Nat.le_refl _,fun x => ?_⟩
    have ne : live w (X x) ≠ z := by
      obtain ⟨i,p⟩ := pos x
      intro e
      rw [e] at p
      exact live.sub p
    exact List.mem_map.mpr ⟨_,(List.mem_erase_of_ne ne).mpr (cov _),rfl⟩)
  have mem : z ∈ rows := cov _
  have ne := List.length_pos_of_mem mem
  unfold cs at ge
  rw [List.length_map,List.length_erase_of_mem mem] at ge
  omega

/-- Old maps are defined on every input. The output must be nonempty if
fewer than k old labels are absent. -/
structure Rule (m k : Nat) where
  out : (Fin m → Prop) → (Fin m → Prop)
  sub : ∀ X i, out X i → X i
  inc : ∀ X Y, (∀ i, X i → Y i) → ∀ i, out X i → out Y i
  some : ∀ X (t : List (Fin m)), t.Nodup → t.length < k →
    (∀ i, ¬X i → i ∈ t) → ∃ i, out X i

def old {a : 2 ≤ k} {b : k ≤ m} (C : (skeleton a b).Assignment) : Rule m k where
  out X i := ∃ y, (∀ j, ¬y.val.has j → X j) ∧ ¬(C.value y).has i
  sub := by
    rintro X i ⟨y,s,h⟩
    exact s _ fun hi => h (C.extensive _ i hi)
  inc := by
    rintro X Y e i ⟨y,s,h⟩
    exact ⟨y,fun j hj => e _ (s _ hj),h⟩
  some := by
    intro X t nd lt sub
    have miss : ∃ i, i ∈ List.finRange m ∧ ¬¬X i := by
      apply Classical.byContradiction
      intro bad
      have le := (List.nodup_finRange m).length_le_of_subset (l₂ := t)
        (fun i hi => sub _ fun hx => bad ⟨i,hi,fun e => e hx⟩)
      rw [List.length_finRange] at le
      omega
    let y : (skeleton a b).Input :=
      ⟨⟨fun i => ¬X i,fun _ _ => List.mem_finRange _,miss⟩,t,nd,lt,sub⟩
    obtain ⟨i,_,hi⟩ := (C.value y).miss
    exact ⟨i,y,fun _ h => Classical.byContradiction h,hi⟩

theorem old_cover {a : 2 ≤ k} {b : k ≤ m} (C : (skeleton a b).Assignment)
    {l : List (Family.Subset m)} (cov : Covers l C.value) :
    ∃ rows : List (Fin m → Prop), rows.length = l.length + 1 ∧
      ∀ X, (old C).out X ∈ rows := by
  refine ⟨(fun _ => False) :: l.map (fun y i => ¬y.has i),by simp,?_⟩
  intro X
  apply List.mem_cons.mpr
  by_cases h : ∃ y : (skeleton a b).Input, ∀ j, ¬y.val.has j → X j
  · obtain ⟨y,s⟩ := h
    have sub : ∀ i, ¬X i → y.val.has i :=
      fun i hi => Classical.byContradiction fun e => hi (s i e)
    let z : (skeleton a b).Input :=
      ⟨⟨fun i => ¬X i,fun _ _ => List.mem_finRange _,by
        obtain ⟨i,h,e⟩ := y.val.miss
        exact ⟨i,h,fun no => e (sub _ no)⟩⟩,(skeleton a b).down sub y.property⟩
    right
    refine List.mem_map.mpr ⟨_,cov z,?_⟩
    funext i
    apply propext
    constructor
    · intro hi
      exact ⟨z,fun _ h => Classical.byContradiction h,hi⟩
    rintro ⟨u,su,hi⟩
    have le : z.val ≤ u.val :=
      fun j hj => Classical.byContradiction fun no => hj (su j no)
    exact fun no => hi (C.inc le _ no)
  left
  funext i
  exact propext ⟨fun ⟨y,s,_⟩ => h ⟨y,s⟩, False.elim⟩

/-- A slot of the packet is indexed by an old label and a spare index. -/
abbrev Slot (m : Nat) := Fin m × Fin m

inductive Label (m k p : Nat) where
  | original : Fin m → Label m k p
  | dummy : Fin k → Label m k p
  | fresh : Fin p → Slot m → Label m k p

open Label

def pairs (l : List A) (r : List B) : List (A × B) :=
  l.flatMap fun a => r.map (fun b => (a,b))

theorem pairs_length (l : List A) (r : List B) :
    (pairs l r).length = l.length * r.length := by
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    unfold pairs at *
    simp [ih,Nat.succ_mul,Nat.add_comm]

theorem pairs_mem {x : A × B} {l : List A} {r : List B} :
    x ∈ pairs l r ↔ x.1 ∈ l ∧ x.2 ∈ r := by
  rcases x with ⟨a,b⟩
  simp [pairs]

theorem pairs_nd {l : List A} {r : List B} (dl : l.Nodup) (dr : r.Nodup) :
    (pairs l r).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨ha,dd⟩ := List.nodup_cons.mp dl
    apply List.nodup_append.mpr
    refine ⟨map_distinct dr (fun _ _ h => (Prod.mk.inj h).2),ih dd,?_⟩
    intro x hx y hy e
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    subst y
    exact ha (pairs_mem.mp hy).1

def slots (m : Nat) := pairs (List.finRange m) (List.finRange m)

theorem slot_mem (x : Slot m) : x ∈ slots m :=
  pairs_mem.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩

def base (m k p : Nat) : List (Label m k p) :=
  (List.finRange m).map original ++ (List.finRange k).map dummy

def ground (m k p : Nat) : List (Label m k p) := base m k p ++
  (pairs (List.finRange p) (slots m)).map (fun x => fresh x.1 x.2)

theorem base_size : (base m k p).length = m+k := by
  simp [base]

theorem ground_size : (ground m k p).length = m+(k+m*m*p) := by
  simp only [ground,List.length_append,base_size,List.length_map,pairs_length,slots,
    List.length_finRange]
  rw [Nat.mul_comm p, Nat.add_assoc]

theorem ground_mem (i : Label m k p) : i ∈ ground m k p := by
  cases i with
  | original a => exact List.mem_append.mpr (.inl
      (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,List.mem_finRange _,rfl⟩))))
  | dummy a => exact List.mem_append.mpr (.inl
      (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a,List.mem_finRange _,rfl⟩))))
  | fresh a b => exact List.mem_append.mpr (.inr
      (List.mem_map.mpr ⟨(a,b),pairs_mem.mpr ⟨List.mem_finRange _,slot_mem _⟩,rfl⟩))

theorem ground_nd : (ground m k p).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_,map_distinct (pairs_nd (List.nodup_finRange _)
    (pairs_nd (List.nodup_finRange _) (List.nodup_finRange _))) ?_,?_⟩
  · refine List.nodup_append.mpr ⟨map_distinct (List.nodup_finRange _) (fun _ _ => original.inj),
      map_distinct (List.nodup_finRange _) (fun _ _ => dummy.inj),?_⟩
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp
  · intro i j e
    exact Prod.ext (fresh.inj e).1 (fresh.inj e).2
  intro x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  rcases List.mem_append.mp hx with h|h <;>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h <;> simp

def trace (X : Label m k p → Prop) (i : Fin m) := X (original i)

def UsesFresh (X : Label m k p → Prop) := ∃ a b, X (fresh a b)

theorem old_wins (H : Rule m k) {E : Label m k p → Prop}
    (sz : Size E (m+1)) (no : ¬UsesFresh E) : ∃ i, H.out (trace E) i := by
  obtain ⟨s,nd,l,hs⟩ := sz
  obtain ⟨t,dt,ht⟩ := listed (List.finRange m) (List.nodup_finRange m)
    List.mem_finRange (fun i => ¬trace E i)
  have both : (s ++ t.map original).Nodup := by
    refine List.nodup_append.mpr ⟨nd,map_distinct dt (fun _ _ => original.inj),?_⟩
    intro x hx y hy e
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    subst x
    exact (ht j).mp hj ((hs _).mp hx)
  have sub : s ++ t.map original ⊆ base m k p := by
    intro x hx
    cases x with
    | original i => exact List.mem_append.mpr (.inl
        (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
    | dummy i => exact List.mem_append.mpr (.inr
        (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
    | fresh i j =>
      rcases List.mem_append.mp hx with h|h
      · exact (no ⟨i,j,(hs _).mp h⟩).elim
      obtain ⟨_,_,e⟩ := List.mem_map.mp h
      contradiction
  have le := both.length_le_of_subset sub
  rw [List.length_append,List.length_map,base_size] at le
  exact H.some _ t dt (by omega) (fun _ => (ht _).mpr)

def Tag (H : Rule m k) (E : Label m k p → Prop) (i : Fin m) :=
  UsesFresh E ∧ (∀ a b, E (fresh a b) → b.1 = i) ∧ H.out (trace E) i

/-- If a tag can be read, it wins. In all cases dummies never win and
every original winner is an old survivor. -/
def Correct (H : Rule m k) (E : Label m k p → Prop) (x : Label m k p) :=
  (∀ i, Tag H E i → x = original i) ∧
    match x with
    | original i => H.out (trace E) i
    | dummy _ => False
    | fresh _ _ => True

theorem choose (H : Rule m k) (E : Label m k p → Prop)
    (sz : Size E (m+1)) : ∃ x : {i // E i}, Correct H E x.val := by
  by_cases h : ∃ i, Tag H E i
  · obtain ⟨i,⟨a,b,e⟩,same,hi⟩ := h
    refine ⟨⟨original i,H.sub _ _ hi⟩,?_,hi⟩
    intro j t
    exact congrArg original ((same a b e).symm.trans (t.2.1 a b e))
  have none (j : Fin m) (t : Tag H E j) : False := h ⟨j,t⟩
  by_cases n : UsesFresh E
  · obtain ⟨a,b,e⟩ := n
    exact ⟨⟨fresh a b,e⟩,fun i h => (none i h).elim,True.intro⟩
  obtain ⟨i,hi⟩ := old_wins H sz n
  exact ⟨⟨original i,H.sub _ _ hi⟩,fun j h => (none j h).elim,hi⟩

noncomputable def encode (H : Rule m k) (p : Nat) : Table (Label m k p) m :=
  fun E sz => Classical.choose (choose H E sz)

theorem correct (H : Rule m k) (E : Label m k p → Prop)
    (sz : Size E (m+1)) : Correct H E (encode H p E sz).val :=
  Classical.choose_spec (choose H E sz)

theorem no_dummy (H : Rule m k) (X : Label m k p → Prop) (i : Fin k) :
    ¬live (encode H p) X (dummy i) := by
  rintro ⟨E,sz,_,e⟩
  have c := correct H E sz
  rw [e] at c
  exact c.2

theorem only_old (H : Rule m k) {X : Label m k p → Prop} {i : Fin m}
    (h : live (encode H p) X (original i)) : H.out (trace X) i := by
  obtain ⟨E,sz,sub,e⟩ := h
  have c := correct H E sz
  rw [e] at c
  exact H.inc (trace E) _ (fun _ => sub _) _ c.2

def Full (X : Label m k p → Prop) := ∃ a, ∀ b, X (fresh a b)

/-- One complete packet gives the reverse inclusion on old labels. -/
theorem decode (H : Rule m k) {X : Label m k p → Prop}
    (ok : Full X) {i : Fin m} (hi : H.out (trace X) i) :
    live (encode H p) X (original i) := by
  obtain ⟨a,packet⟩ := ok
  obtain ⟨s,ds,hs⟩ := listed (List.finRange m) (List.nodup_finRange m)
    List.mem_finRange (trace X)
  have le : s.length ≤ m := by
    have := ds.length_le_of_subset (l₂ := List.finRange m) (fun _ _ => List.mem_finRange _)
    simpa using this
  have pos := List.length_pos_of_mem ((hs _).mpr (H.sub _ _ hi))
  let t := (List.finRange m).take (m+1-s.length)
  have len : t.length = m+1-s.length := by
    simp only [t,List.length_take,List.length_finRange]
    exact Nat.min_eq_left (by omega)
  let f := fun j : Fin m => (fresh a (i,j) : Label m k p)
  let u : List (Label m k p) := s.map original ++ t.map f
  have nd : u.Nodup := by
    refine List.nodup_append.mpr ⟨map_distinct ds (fun _ _ => original.inj),
      map_distinct ((List.take_sublist _ _).nodup (List.nodup_finRange _))
        (fun _ _ e => (Prod.mk.inj (fresh.inj e).2).2),?_⟩
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp [f]
  have l : u.length = m+1 := by
    simp only [u,List.length_append,List.length_map,len]
    omega
  let E := fun j => j ∈ u
  have sz : Size E (m+1) := size_of_list nd l
  have sub : ∀ j, E j → X j := by
    intro j hj
    rcases List.mem_append.mp hj with h|h <;> obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    · exact (hs _).mp hb
    exact packet _
  refine ⟨E,sz,sub,(correct H E sz).1 _ ?_⟩
  refine ⟨?_,?_,H.inc (trace X) (trace E) ?_ i hi⟩
  · obtain ⟨j,hj⟩ := List.length_pos_iff_exists_mem.mp (show 0 < t.length by omega)
    exact ⟨a,(i,j),List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j,hj,rfl⟩))⟩
  · intro c b h
    rcases List.mem_append.mp h with e|e
    · obtain ⟨_,_,bad⟩ := List.mem_map.mp e
      contradiction
    obtain ⟨_,_,eq⟩ := List.mem_map.mp e
    exact congrArg Prod.fst (fresh.inj eq).2.symm
  intro j hj
  exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨j,(hs _).mpr hj,rfl⟩))

theorem proper_rows {g : List A} (nd : g.Nodup) (all : ∀ i, i ∈ g) :
    ∃ rows : List (A → Prop), rows.length = 2^g.length-1 ∧
      ∀ X, (∃ i, ¬X i) → X ∈ rows := by
  obtain ⟨l,_,len,cov⟩ := enumerate nd
  refine ⟨l.map Cube.has,by simp [len],?_⟩
  rintro X ⟨i,hi⟩
  let x : Cube g := ⟨X,fun j _ => all j,⟨i,all i,hi⟩⟩
  exact List.mem_map.mpr ⟨x,cov _,rfl⟩

theorem all_rows {g : List A} (nd : g.Nodup) (all : ∀ i, i ∈ g) :
    ∃ rows : List (A → Prop), rows.length = 2^g.length ∧ ∀ X, X ∈ rows := by
  obtain ⟨l,len,cov⟩ := proper_rows nd all
  refine ⟨(fun _ => True) :: l,?_,?_⟩
  · rw [List.length_cons,len]
    exact Nat.sub_add_cancel Nat.one_le_two_pow
  intro X
  apply List.mem_cons.mpr
  by_cases h : ∃ i, ¬X i
  · exact .inr (cov _ h)
  exact .inl (funext fun i => propext ⟨fun _ => True.intro,
    fun _ => Classical.byContradiction fun hi => h ⟨i,hi⟩⟩)

theorem tuples (l : List A) (p : Nat) :
    ∃ rows : List (Fin p → A), rows.length = l.length ^ p ∧
      ∀ X, (∀ i, X i ∈ l) → X ∈ rows := by
  induction p with
  | zero =>
    refine ⟨[Fin.elim0],by simp,fun X _ => List.mem_singleton.mpr ?_⟩
    exact funext fun i => Fin.elim0 i
  | succ p ih =>
    obtain ⟨r,len,cov⟩ := ih
    let glue (x : (Fin p → A) × A) : Fin (p+1) → A :=
      Fin.cases (motive := fun _ => A) x.2 x.1
    refine ⟨(pairs r l).map glue,by simp [pairs_length,len,Nat.pow_succ],?_⟩
    intro X h
    refine List.mem_map.mpr ⟨(fun i => X i.succ, X 0),
      pairs_mem.mpr ⟨cov _ (fun i => h _), h 0⟩,?_⟩
    funext i
    cases i using Fin.cases <;> simp [glue]

def join (x : (Fin m → Prop) × (Fin p → Slot m → Prop)) :
    Label m k p → Prop
  | original i => x.1 i
  | dummy _ => False
  | fresh a b => x.2 a b

def combine (k : Nat) (l : List (Fin m → Prop))
    (r : List (Fin p → Slot m → Prop)) : List (Label m k p → Prop) :=
  (pairs l r).map join

theorem combine_live {H : Rule m k} {X : Label m k p → Prop}
    {l : List (Fin m → Prop)} {r : List (Fin p → Slot m → Prop)}
    (oldPart : trace (live (encode H p) X) ∈ l)
    (freshPart : (fun a b => live (encode H p) X (fresh a b)) ∈ r) :
    live (encode H p) X ∈ combine k l r := by
  refine List.mem_map.mpr ⟨(_, _), pairs_mem.mpr ⟨oldPart,freshPart⟩,?_⟩
  funext i
  cases i with
  | original | fresh => rfl
  | dummy i => exact propext ⟨False.elim,no_dummy H X i⟩

/-- An incomplete packet in the input cannot be complete in the output. -/
theorem encode_cover (H : Rule m k) {l : List (Fin m → Prop)}
    (cov : ∀ X, H.out X ∈ l) (p : Nat) :
    ∃ rows : List (Label m k p → Prop),
      rows.length = l.length * (2^(m*m))^p + 2^m * (2^(m*m)-1)^p ∧
      ∀ X, live (encode H p) X ∈ rows := by
  have nd : (slots m).Nodup := pairs_nd (List.nodup_finRange _) (List.nodup_finRange _)
  have sl : (slots m).length = m*m := by simp [slots,pairs_length]
  obtain ⟨a,la,ca⟩ := all_rows (List.nodup_finRange m) List.mem_finRange
  obtain ⟨b,lb,cb⟩ := all_rows nd slot_mem
  obtain ⟨c,lc,cc⟩ := proper_rows nd slot_mem
  obtain ⟨r,lr,cr⟩ := tuples b p
  obtain ⟨s,ls,cs⟩ := tuples c p
  refine ⟨combine k l r ++ combine k a s,?_,?_⟩
  · simp only [List.length_append,combine,List.length_map,pairs_length,
      la,List.length_finRange,lr,ls,lb,lc,sl]
  intro X
  apply List.mem_append.mpr
  by_cases ok : Full X
  · have e : trace (live (encode H p) X) = H.out (trace X) :=
      funext fun _ => propext ⟨only_old H,decode H ok⟩
    exact .inl (combine_live (by rw [e]; exact cov _) (cr _ fun _ => cb _))
  right
  apply combine_live (ca _)
  apply cs
  intro i
  apply cc
  apply Classical.byContradiction
  intro bad
  exact ok ⟨i,fun j => live.sub (Classical.byContradiction fun no => bad ⟨j,no⟩)⟩

theorem bernoulli (z p : Nat) : (z+p)*z^p ≤ z*(z+1)^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    calc
      (z+(p+1))*z^(p+1) = (z+p)*z^p*z + z^p*z := by
        rw [Nat.pow_succ,← Nat.add_assoc,Nat.succ_mul,Nat.mul_assoc]
      _ ≤ (z+p)*z^p*z + (z+p)*z^p := by
        rw [Nat.mul_comm (z^p) z]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      _ = (z+p)*z^p*(z+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ ≤ z*(z+1)^p*(z+1) := Nat.mul_le_mul_right _ ih
      _ = z*(z+1)^(p+1) := by rw [Nat.pow_succ,Nat.mul_assoc]

theorem negligible (z : Nat) (hz : 0 < z) (m : Nat) :
    2^m*z^(2^m*(z+1)) < (z+1)^(2^m*(z+1)) := by
  let p := 2^m*(z+1)
  have lt : z*2^m < z+p := by
    unfold p
    rw [Nat.mul_comm z, Nat.mul_add,Nat.mul_one]
    have : 1 ≤ 2^m := Nat.one_le_two_pow
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := z)
  rw [← Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos hz)) (bernoulli z p)

theorem count_rule (h : Single) (a : 2 ≤ k) (b : k ≤ m)
    (H : Rule m k) {l : List (Fin m → Prop)} (cov : ∀ X, H.out X ∈ l) :
    2^k ≤ l.length := by
  let z := 2^(m*m)-1
  let p := 2^m*(z+1)
  have pow : z+1 = 2^(m*m) := Nat.sub_add_cancel Nat.one_le_two_pow
  have hz : 0 < z := by
    have mm := Nat.mul_pos (show 0 < m by omega) (show 0 < m by omega)
    have : 1 < 2^(m*m) := Nat.one_lt_two_pow (by omega)
    omega
  obtain ⟨rows,len,all⟩ := encode_cover H cov p
  have le := h _ (ground m k p) ground_nd ground_mem (k+m*m*p) m
    (by omega) ground_size (encode H p) rows all
  rw [len,Nat.pow_add,Nat.pow_mul 2 (m*m) p,← pow] at le
  have lt : 2^k*(z+1)^p < (l.length+1)*(z+1)^p := by
    rw [Nat.succ_mul]
    exact Nat.lt_of_le_of_lt le (Nat.add_lt_add_left (negligible z hz m) _)
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right lt)

theorem all_of_single (h : Single) : AllRanks := by
  rintro k m a b n ⟨C,l,len,cov⟩
  obtain ⟨rows,size,all⟩ := old_cover C cov
  have le := count_rule h a b (old C) all
  omega

theorem iff_all : Single ↔ AllRanks :=
  ⟨all_of_single,of_all⟩

/-- This is an equivalence of universal statements. In the model direction
one must minimize at a least failing rank, as in OmissionRank.counterexample. -/
theorem iff_algebras : Single ↔
    ∀ (D : Type) [Pos D] [Action D] [Complete D],
      Scott D → Core D → Reflects D → SmallMaps 2 D →
        ∀ n, First D n → Proposed n :=
  iff_all.trans OmissionRank.iff_algebras

end Independent.OmissionWinners
