import OmissionRank

/-! Loss two. Predicates represent subsets. A ground list can shrink
without changing the label type. Every cover counts the empty output
when an allowed input has that output. -/
namespace Independent.OmissionTwo
open WitnessCube FiniteRange Spectrum

variable {A : Type} {v u : List A} {H : (A → Prop) → A → Prop}
  {s t : A → Prop} {G J : (A → Prop) → Prop} {x y z a b : A} {k n : Nat}

def On (v : List A) (s : A → Prop) := ∀ i, s i → i ∈ v
def incl (s t : A → Prop) := ∀ i, s i → t i
def one (x i : A) := i = x
def pair (x y i : A) := i = x ∨ i = y
def add (x : A) (s : A → Prop) (i : A) := i = x ∨ s i
def cut (x : A) (s : A → Prop) (i : A) := i ≠ x ∧ s i
def pos (H : (A → Prop) → A → Prop) (x : A) (s : A → Prop) :=
  cut x (H (add x s))
def Zero (s : A → Prop) := ∀ i, ¬s i

def Eligible (H : (A → Prop) → A → Prop) (s : A → Prop) :=
  ∃ x y, s x ∧ s y ∧ x ≠ y ∧ Zero (H (pair x y))

def Up (G : (A → Prop) → Prop) := ∀ s t, incl s t → G s → G t

/-- Loss at most two is expressed by forcing every further selected
label to survive once two distinct selected labels have been lost. -/
structure Valid (v : List A) (H : (A → Prop) → A → Prop) : Prop where
  sub : ∀ s, incl (H s) s
  inc : ∀ s t, incl s t → incl (H s) (H t)
  cap : ∀ s x y, x ∈ v → y ∈ v → x ≠ y → s x → s y → ¬H s x → ¬H s y →
    ∀ z ∈ v, s z → z ≠ x → z ≠ y → H s z

theorem pair_sub (hx : s x) (hy : s y) : incl (pair x y) s := by
  rintro i (rfl|rfl) <;> assumption

theorem pair_flip (x y : A) : pair x y = pair y x :=
  funext fun _ => propext Or.comm

theorem add_sub (hx : t x) (e : incl s t) : incl (add x s) t := by
  rintro i (rfl|h)
  · exact hx
  exact e _ h

theorem into_add (x : A) (s : A → Prop) : incl s (add x s) := fun _ => Or.inr

theorem eligible_up (H : (A → Prop) → A → Prop) : Up (Eligible H) := by
  rintro s t e ⟨i,j,hi,hj,d,h⟩
  exact ⟨i,j,e i hi,e j hj,d,h⟩

theorem Valid.restrict (h : Valid v H) (e : u ⊆ v) : Valid u H :=
  ⟨h.sub, h.inc, fun s i j hi hj d si sj a b z hz =>
    h.cap s i j (e hi) (e hj) d si sj a b z (e hz)⟩

theorem Valid.lost (h : Valid v H) (e : incl s t)
    (l : ∀ i, s i → ¬H t i) : Zero (H s) :=
  fun i hi => l i (h.sub _ _ hi) (h.inc _ _ e i hi)

theorem Valid.miss_pair (h : Valid v H) (sx : s x) (sy : s y)
    (l : ¬H s x) (r : ¬H s y) : Zero (H (pair x y)) := by
  apply h.lost (pair_sub sx sy)
  rintro i (rfl|rfl) <;> assumption

theorem Valid.empty_one (h : Valid v H) (l : ¬H (one x) x) : Zero (H (one x)) :=
  fun i hi => l (by have e : i = x := h.sub (one x) i hi; exact e ▸ hi)

section
variable [DecidableEq A]

theorem Valid.project (h : Valid v H) (nd : v.Nodup) (x : A) :
    Valid (v.erase x) (pos H x) where
  sub s i hi := (h.sub _ _ hi.2).resolve_left hi.1
  inc s t e i hi := ⟨hi.1,h.inc _ _ (add_sub (Or.inl rfl)
    (fun j hj => Or.inr (e j hj))) i hi.2⟩
  cap s i j hi hj ne si sj ni nj z hz sz zi zj := by
    obtain ⟨ix,iv⟩ := nd.mem_erase_iff.mp hi
    obtain ⟨jx,jv⟩ := nd.mem_erase_iff.mp hj
    obtain ⟨zx,zv⟩ := nd.mem_erase_iff.mp hz
    exact ⟨zx,h.cap (add x s) i j iv jv ne (Or.inr si) (Or.inr sj)
      (fun w => ni ⟨ix,w⟩) (fun w => nj ⟨jx,w⟩) z zv (Or.inr sz) zi zj⟩

theorem Valid.back (h : Valid v H) (nd : v.Nodup) (e : On (v.erase x) s)
    (w : Zero (pos H x s)) : Zero (H s) := by
  intro i hi
  exact w i ⟨(nd.mem_erase_iff.mp (e i (h.sub _ _ hi))).1,
    h.inc s _ (into_add x s) i hi⟩

theorem Valid.lift (h : Valid v H) (nd : v.Nodup) (hx : x ∈ v)
    (e : On (v.erase x) s) (w : Eligible (pos H x) s) : H (add x s) x := by
  obtain ⟨i,j,si,sj,d,z⟩ := w
  obtain ⟨ix,iv⟩ := nd.mem_erase_iff.mp (e i si)
  obtain ⟨jx,jv⟩ := nd.mem_erase_iff.mp (e j sj)
  apply h.inc (add x (pair i j)) (add x s) (add_sub (Or.inl rfl)
    (fun a ha => Or.inr (pair_sub si sj a ha)))
  exact h.cap (add x (pair i j)) i j iv jv d (Or.inr (.inl rfl)) (Or.inr (.inr rfl))
    (fun p => z i ⟨ix,p⟩) (fun p => z j ⟨jx,p⟩) x hx (Or.inl rfl) ix.symm jx.symm

end

/-- Any list covering the indicated outputs has at least 2^k entries. -/
def Many (v : List A) (H : (A → Prop) → A → Prop)
    (G : (A → Prop) → Prop) (k : Nat) :=
  ∀ rows : List (A → Prop), (∀ s, On v s → G s → H s ∈ rows) → 2^k ≤ rows.length

abbrev Plain (v : List A) (H : (A → Prop) → A → Prop) (k : Nat) :=
  Many v H (fun _ => True) k

theorem Many.weaken (p : Many v H G k)
    (e : ∀ s, On v s → G s → J s) : Many v H J k :=
  fun rows cov => p rows (fun s sv ok => cov s sv (e s sv ok))

theorem Many.start (sv : On v s) (ok : G s) : Many v H G 0 :=
  fun _ cov => List.length_pos_of_mem (cov s sv ok)

theorem Many.two (sv : On v s) (tv : On v t) (gs : G s) (gt : G t)
    (ne : H s ≠ H t) : Many v H G 1 := by
  intro rows cov
  have nd : [H s, H t].Nodup := by simp [ne]
  apply nd.length_le_of_subset
  intro z hz
  rcases List.mem_cons.mp hz with rfl|h
  · exact cov s sv gs
  rw [List.mem_singleton.mp h]
  exact cov t tv gt

theorem partition (rows : List A) (p : A → Bool) :
    (rows.filter p).length + (rows.filter (fun y => !(p y))).length =
      rows.length := by
  induction rows with
  | nil => rfl
  | cons y ys ih => cases h : p y <;> simp [h] <;> omega

section
variable [DecidableEq A] {F : (A → Prop) → Prop}

theorem On.down (e : On (v.erase x) s) : On v s := fun i si => List.erase_subset (e i si)

theorem On.with (e : On (v.erase x) s) (hx : x ∈ v) : On v (add x s) := by
  rintro i (rfl|h)
  · exact hx
  exact e.down i h

theorem Many.fromPos (hx : x ∈ v) (p : Many (v.erase x) (pos H x) J k)
    (e : ∀ s, On (v.erase x) s → J s → G (add x s)) : Many v H G k := by
  intro rows cov
  rw [← List.length_map (f := cut x)]
  apply p
  intro s sv js
  exact List.mem_map.mpr ⟨_,cov _ (sv.with hx) (e _ sv js),rfl⟩

theorem Many.split (h : Valid v H) (nd : v.Nodup) (hx : x ∈ v)
    (p : Many (v.erase x) H F k) (q : Many (v.erase x) (pos H x) J k)
    (no : ∀ s, On (v.erase x) s → F s → G s)
    (yes : ∀ s, On (v.erase x) s → J s → G (add x s) ∧ H (add x s) x) :
    Many v H G (k+1) := by
  classical
  intro rows cov
  let bit (r : A → Prop) := decide (r x)
  have l := p (rows.filter fun y => !(bit y)) (by
    intro s sv fs
    have off : ¬ H s x := fun t => nd.not_mem_erase (sv _ (h.sub s x t))
    exact List.mem_filter.mpr ⟨cov _ sv.down (no _ sv fs),by simp [bit,off]⟩)
  have r := q ((rows.filter bit).map (cut x)) (by
    intro s sv js
    obtain ⟨gs,onx⟩ := yes _ sv js
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr
      ⟨cov _ (sv.with hx) gs,by simp [bit,onx]⟩,rfl⟩)
  rw [Nat.pow_succ]
  rw [List.length_map] at r
  have := partition rows bit
  omega

end

/-- At most n labels, with rank exactly two less than the ground size. -/
def Basic (A : Type) (n : Nat) :=
  ∀ (v : List A) (H : (A → Prop) → A → Prop) (k : Nat), v.Nodup →
    v.length ≤ n → v.length = k+2 → Valid v H → Plain v H k

end Independent.OmissionTwo
