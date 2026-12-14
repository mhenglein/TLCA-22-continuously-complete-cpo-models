import FamilyResult

/-! From the uniform inequality to representation and back (C018, Theorem 4.2).
Covers can repeat values and include unused entries. The actual construction
realizes the minimum on a family. An individual cover only bounds it above. -/
namespace Independent.OmissionRank
open Family FiniteRange WitnessCube Spectrum
universe u
variable {m k n : Nat}

/-- Containment in a list of fewer than k distinct labels. -/
def Short (k : Nat) (x : Family.Subset m) : Prop :=
  ∃ t : List (Fin m), t.Nodup ∧ t.length < k ∧ ∀ i, x.has i → i ∈ t

def skeleton (a : 2 ≤ k) (b : k ≤ m) : Complex m where
  two := Nat.le_trans a b
  face := Short k
  down := by
    rintro p q h ⟨t,d,l,v⟩
    exact ⟨t,d,l,fun i hi => v _ (h i hi)⟩
  single i := ⟨[i],by simp,by simp; omega,fun _ h => List.mem_singleton.mpr h⟩

/-- Uniform lower bound for this rank, on every finite ground set. -/
def Bound (k : Nat) := ∀ (m : Nat) (a : 2 ≤ k) (b : k ≤ m) (n : Nat),
  (skeleton a b).Fits n → 2^k ≤ n+1

def AllRanks := ∀ k, Bound k
def Proposed (n : Nat) := ∃ k, 2 ≤ k ∧ n = 2^k - 1

def Uncovered (A : Complex m) (t : List (Fin m)) :=
  ∀ x : A.Input, ¬ ∀ i ∈ t, x.val.has i

/-- The shortest nonface may be the entire ground set. -/
theorem shortest (A : Complex m) :
    ∃ t : List (Fin m), t.Nodup ∧ Uncovered A t ∧ 2 ≤ t.length ∧ t.length ≤ m ∧
      ∀ x : Family.Subset m, Short t.length x → A.face x := by
  let P := fun j => ∃ t : List (Fin m), t.Nodup ∧ Uncovered A t ∧ t.length = j
  have full : P m := by
    refine ⟨List.finRange m,List.nodup_finRange _,?_,List.length_finRange⟩
    intro x h
    obtain ⟨i,hi,e⟩ := x.val.miss
    exact e (h i hi)
  obtain ⟨j,⟨t,d,h,rfl⟩,min⟩ := leastSize P full
  refine ⟨t,d,h,?_,min _ full,?_⟩
  · cases t with
    | nil => exact False.elim (h A.empty (by simp))
    | cons i l =>
      cases l with
      | nil =>
        apply False.elim
        exact h (A.point i) (fun a ha => List.mem_singleton.mp ha)
      | cons j l => simp
  · rintro x ⟨s,ds,len,sub⟩
    apply Classical.byContradiction
    intro bad
    apply Nat.not_le_of_lt len
    apply min s.length
    exact ⟨s,ds,fun y hy => bad (A.down (fun i hi => hy i (sub i hi)) y.property),rfl⟩

theorem upper (A : Complex m) {t : List (Fin m)}
    (d : t.Nodup) (bad : Uncovered A t) : A.Fits (2 ^ t.length - 1) := by
  let restrict (x : A.Input) : Cube t := {
    has := fun i => i ∈ t ∧ x.val.has i
    sub := fun _ h => h.1
    miss := by
      apply Classical.byContradiction
      intro no
      exact bad x (fun i hi => Classical.byContradiction fun e =>
        no ⟨i,hi,fun h => e h.2⟩) }
  let enlarge (x : Cube t) : Family.Subset m := {
    has := fun i => i ∉ t ∨ x.has i
    sub := fun i _ => List.mem_finRange i
    miss := by
      obtain ⟨i,hi,e⟩ := x.miss
      exact ⟨i,List.mem_finRange _,fun h => h.elim (fun f => f hi) e⟩ }
  let C : A.Assignment := {
    value := fun x => enlarge (restrict x)
    inc := fun _ _ sub i h => h.imp id (fun v => ⟨v.1,sub i v.2⟩)
    extensive := by
      intro x i hi
      by_cases e : i ∈ t
      · exact .inr ⟨e,hi⟩
      exact .inl e }
  obtain ⟨xs,_,l,all⟩ := enumerate d
  exact ⟨C,xs.map enlarge,by simp [l],fun p =>
    List.mem_map.mpr ⟨_,all (restrict p),rfl⟩⟩

theorem minimum_le {A : Complex m} (h : A.Minimum n) {l : Nat} (f : A.Fits l) :
    n ≤ l := by
  obtain ⟨C,xs,len,cov⟩ := f
  apply Nat.le_of_not_lt
  intro lt
  exact h.2 ⟨C,xs,by omega,cov⟩

theorem classify_minimum (all : AllRanks) {A : Complex m} (h : A.Minimum n) :
    Proposed n := by
  obtain ⟨t,d,bad,lo,hi,short⟩ := shortest A
  have le := minimum_le h (upper A d bad)
  obtain ⟨C,xs,len,cov⟩ := h.1
  let lift (x : (skeleton lo hi).Input) : A.Input := ⟨x.val,short _ x.property⟩
  let D : (skeleton lo hi).Assignment := {
    value := fun x => C.value (lift x)
    inc := fun _ _ sub => C.inc sub
    extensive := fun x => C.extensive (lift x) }
  have ge := all _ m lo hi n ⟨D,xs,len,fun x => cov (lift x)⟩
  exact ⟨_,lo,by omega⟩

/-- Every carrier universe is allowed for extraction. -/
theorem classify (all : AllRanks) {D : Type u} [Pos D] [Action D] [Complete D]
    (s : Scott D) (M : Core D) (r : Reflects D) (two : SmallMaps 2 D)
    (h : First D n) : Proposed n := by
  obtain ⟨_,_,a⟩ := Family.extract s M r two h
  exact classify_minimum all a

noncomputable def contains (i : Fin m) (x : Family.Subset m) : Bool := by
  classical
  exact decide (x.has i)

theorem contains_iff (i : Fin m) (x : Family.Subset m) :
    contains i x = true ↔ x.has i := by
  classical
  simp [contains]

/-- Adjoin the distinguished label. Keeping the original ground set here
is legitimate because the new input still fits in fewer than m labels. -/
def insert (a : 2 ≤ k) (b : k+1 ≤ m) (i : Fin m)
    (x : (skeleton a (Nat.le_of_succ_le b)).Input) :
    (skeleton (Nat.le.step a) b).Input := by
  have small : ∃ t : List (Fin m), t.Nodup ∧ t.length < k+1 ∧
      ∀ j, j = i ∨ x.val.has j → j ∈ t := by
    obtain ⟨t,nd,len,e⟩ := x.property
    by_cases h : i ∈ t
    · exact ⟨t,nd,by omega,fun j hj => hj.elim (fun eq => eq.symm ▸ h) (e j)⟩
    exact ⟨i :: t,List.nodup_cons.mpr ⟨h,nd⟩,by simp [len],
      fun j hj => List.mem_cons.mpr (hj.imp id (e j))⟩
  have miss : ∃ j, j ∈ List.finRange m ∧ ¬ (j = i ∨ x.val.has j) := by
    apply Classical.byContradiction
    intro no
    obtain ⟨t,_,len,h⟩ := small
    have le := count (List.nodup_finRange m) (ys := t) (fun j hj =>
      h j (Classical.byContradiction fun bad => no ⟨j,hj,bad⟩))
    rw [List.length_finRange] at le
    omega
  exact ⟨⟨fun j => j = i ∨ x.val.has j,fun j _ => List.mem_finRange _,miss⟩,small⟩

theorem positive (prev : Bound k) (a : 2 ≤ k) (b : k+1 ≤ m)
    (C : (skeleton (Nat.le.step a) b).Assignment)
    {xs : List (Family.Subset m)} (cov : Covers xs C.value) (i : Fin m) :
    2^k ≤ (xs.filter (contains i)).length+1 := by
  let D : (skeleton a (Nat.le_of_succ_le b)).Assignment := {
    value := fun x => C.value (insert a b i x)
    inc := fun _ _ sub => C.inc (fun j h => Or.imp id (sub j) h)
    extensive := fun x j h => C.extensive _ j (Or.inr h) }
  apply prev _ a (Nat.le_of_succ_le b) _
  refine ⟨D,xs.filter (contains i),Nat.le_refl _,?_⟩
  intro x
  exact List.mem_filter.mpr ⟨cov _, (contains_iff _ _).mpr
    (C.extensive (insert a b i x) i (Or.inl rfl))⟩

theorem partition (xs : List (Family.Subset m)) (i : Fin m) :
    (xs.filter (contains i)).length + (xs.filter (fun x => !(contains i x))).length =
      xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : contains i x <;> simp [h] <;> omega

/-- In an undersized cover at a first failing rank every label has
strictly fewer than the absolute target of entries omitting it. -/
theorem all_omit_less (prev : Bound k) (a : 2 ≤ k) (b : k+1 ≤ m)
    (C : (skeleton (Nat.le.step a) b).Assignment)
    {xs : List (Family.Subset m)} (cov : Covers xs C.value)
    (small : xs.length+1 < 2^(k+1)) (i : Fin m) :
    (xs.filter (fun x => !(contains i x))).length < 2^k := by
  have := positive prev a b C cov i
  have := partition xs i
  rw [Nat.pow_succ] at small
  omega

/-- A sufficient absolute omission bound, with no comparison to the size
of the actual image. All occurrences are counted on arbitrary covers. -/
def OneLabel := ∀ k m (a : 2 ≤ k) (b : k+1 ≤ m)
    (C : (skeleton (Nat.le.step a) b).Assignment)
    (xs : List (Family.Subset m)), Covers xs C.value →
    ∃ i, 2^k ≤ (xs.filter (fun x => !(contains i x))).length

theorem initial (h : k ≤ 2) : Bound k := by
  rintro m a b n ⟨C,xs,l,v⟩
  have eq : k = 2 := by omega
  apply Nat.le_of_not_lt
  intro bad
  rw [eq] at bad
  exact (skeleton a b).noTwo ⟨C,xs,by omega,v⟩

theorem sufficient (h : OneLabel) : AllRanks := by
  intro j
  induction j with
  | zero => exact initial (by decide)
  | succ k ih =>
    by_cases a : 2 ≤ k
    · rintro m _ b n ⟨C,xs,len,cov⟩
      obtain ⟨i,large⟩ := h k m a b C xs cov
      apply Nat.le_of_not_lt
      exact fun bad => Nat.not_lt_of_le large
        (all_omit_less ih a b C cov (by omega) i)
    exact initial (by omega)

theorem between (prev : Bound k) (a : 2 ≤ k) (b : k+1 ≤ m)
    {n : Nat} (h : (skeleton (Nat.le.step a) b).Minimum n)
    (bad : n+1 < 2^(k+1)) : 2^k - 1 < n ∧ n < 2^(k+1) - 1 := by
  obtain ⟨C,xs,len,cov⟩ := h.1
  let e := (skeleton (Nat.le.step a) b).empty
  obtain ⟨i,_,miss⟩ := (C.value e).miss
  have mem : C.value e ∈ xs.filter (fun x => !(contains i x)) := by
    refine List.mem_filter.mpr ⟨cov e,?_⟩
    simp [contains,miss]
  have some := List.length_pos_iff_exists_mem.mpr ⟨_,mem⟩
  have := partition xs i
  have := positive prev a b C cov i
  omega

theorem gap {n : Nat} (lo : 2^k - 1 < n) (hi : n < 2^(k+1) - 1) :
    ¬ Proposed n := by
  rintro ⟨j,_,rfl⟩
  by_cases e : j ≤ k
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) e
    omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ j by omega)
  omega

/-- Realize the minimum on a failing skeleton at the least failing rank.
The table supplying an upper bound need not attain that minimum. -/
theorem counterexample (no : ¬ AllRanks) :
    ∃ k m, ∃ A : Complex m, ∃ n, 2 ≤ k ∧ Bound k ∧ A.Minimum n ∧
      (2^k - 1 < n ∧ n < 2^(k+1) - 1) ∧
      First (Family.Domain A) n ∧ ¬ Proposed n := by
  obtain ⟨j,h⟩ := Classical.not_forall.mp no
  obtain ⟨j,bad,least⟩ := leastSize (fun t => ¬ Bound t) h
  have large : 2 < j := Nat.lt_of_not_ge fun le => bad (initial le)
  cases j with
  | zero => omega
  | succ k =>
    have a : 2 ≤ k := by omega
    have prev : Bound k := Classical.byContradiction fun ng =>
      Nat.not_succ_le_self k (least _ ng)
    unfold Bound at bad
    obtain ⟨m,hm⟩ := Classical.not_forall.mp bad
    obtain ⟨lo,hl⟩ := Classical.not_forall.mp hm
    obtain ⟨b,hb⟩ := Classical.not_forall.mp hl
    obtain ⟨l,small⟩ := Classical.not_forall.mp hb
    have f : (skeleton lo b).Fits l := Classical.byContradiction fun nf =>
      small fun g => (nf g).elim
    have lt := Nat.lt_of_not_ge (fun le => small (fun _ => le))
    obtain ⟨n,hmin⟩ := (skeleton lo b).hasMinimum
    have le := minimum_le hmin f
    have bounds := between prev a b hmin (by omega)
    exact ⟨k,m,_,n,a,prev,hmin,bounds,Family.realize hmin,gap bounds.1 bounds.2⟩

/-- A countermodel can be chosen in the stronger fragment with an
interpretation and all bounded-range continuous maps represented. -/
theorem iff_models : AllRanks ↔
    ∀ (D : Type) [Pos D] [Action D] [Complete D],
      Scott D → Interpretation D → Reflects D → BoundedMaps D →
        SmallMaps 2 D → ∀ n, First D n → Proposed n := by
  constructor
  · intro all D _ _ _ s M r _ two n h
    exact classify all s (M.core (fun _ => s.bot)) r two h
  intro h
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,A,n,_,_,_,_,first,bad⟩ := counterexample no
  exact bad (h (Family.Domain A) (Family.scott _) (Family.model A)
    (Family.reflects _) (Family.allBounded _) (Family.two A) n first)

theorem iff_algebras : AllRanks ↔
    ∀ (D : Type) [Pos D] [Action D] [Complete D],
      Scott D → Core D → Reflects D → SmallMaps 2 D →
        ∀ n, First D n → Proposed n := by
  constructor
  · intro all D _ _ _ s M r two n h
    exact classify all s M r two h
  intro h
  apply iff_models.mpr
  intro D _ _ _ s M r _ two
  exact h D s (M.core (fun _ => s.bot)) r two

end Independent.OmissionRank
