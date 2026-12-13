import Cone

/-! Continuous binary tests. Compactness stops descending sequences directly. -/
namespace Independent.Kit
open Action
universe u
variable {D : Type u} [Pos D] [Action D] {M : Kit D} {a b x y : D}

open Classical
universe v
variable [Complete D] {ι : Type v}

noncomputable def test (l r : D) (p : D → Prop) (x : D) : D := if p x then l else r

omit [Complete D] [Action D] in
theorem tests {p : D → Prop} (h : Lower p) (ab : a ≤ b) :
    Cont (test a b p) := h.branch (constC a) (constC b) (fun _ _ => ab)

theorem testLimit (M : Kit D) (p : ι → D → Prop) (h : ∀ i, Lower (p i))
    (ne : Nonempty ι) (filter : ∀ i j, ∃ k, ∀ x, p k x → p i x ∧ p j x)
    (ab : a ≤ b) :
    Dir (fun i => M.G (test a b (p i))) ∧
    Lim (fun i => M.G (test a b (p i))) (M.G (test a b (fun x => ∀ i, p i x))) := by
  have le {q r : D → Prop} (u : ∀ x, r x → q x) (x) :
      test a b q x ≤ test a b r x := by
    unfold test
    split <;> split
    · exact rr
    · exact ab
    · exact (‹¬ q x› (u _ ‹_›)).elim
    · exact rr
  refine M.approx _ (fun i => tests (h i) ab) ne ?_ (tests (lowerAll h) ab) ?_
  · intro i j
    obtain ⟨k,v⟩ := filter i j
    exact ⟨k,le (fun x t => (v x t).1),le (fun x t => (v x t).2)⟩
  · intro x
    refine ⟨fun i => le (fun _ k => k i) _,fun y hy => ?_⟩
    by_cases l : ∀ i, p i x
    · obtain ⟨i⟩ := ne
      simpa only [test,ite_eq_left l,ite_eq_left (l i)] using hy i
    · obtain ⟨i,hi⟩ := Classical.not_forall.mp l
      simpa only [test,ite_eq_right l,ite_eq_right hi] using hy i

omit [Complete D] [Action D] in
theorem hit {s : ι → D} (cx : Compact x) (d : Dir s) (l : Lim s y) (h : x ≤ y) :
    ∃ i, x ≤ s i := by
  let r : {z : D // ∃ i, s i = z} → D := Subtype.val
  suffices ∃ i, x ≤ r i by
    obtain ⟨⟨_,i,rfl⟩,v⟩ := this
    exact ⟨i,v⟩
  apply cx r _ _ h
  · refine ⟨d.1.elim (fun i => ⟨⟨s i, i, rfl⟩⟩), ?_⟩
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    obtain ⟨k,a,b⟩ := d.2 i j
    exact ⟨⟨s k,k,rfl⟩,a,b⟩
  · refine ⟨?_,fun z hz => l.least z (fun i => hz ⟨_,i,rfl⟩)⟩
    rintro ⟨_,i,rfl⟩
    exact l.up _

theorem hereditary (ha : M.Small a) (ca : Compact a)
    (hb : M.Small b) (ba : b ≤ a) : Compact b := by
  intro ι s y d l by'
  let f (i : ι) (t : D) := if t ≤ b then a ⬝ s i else a
  let g (t : D) := if t ≤ b then a ⬝ y else a
  have cg : Cont g := (below b).branch (constC _) (constC _) (fun _ _ => ha.left y)
  have mono {i j} (k : s i ≤ s j) (t) : f i t ≤ f j t := by
    unfold f
    split
    · exact am rr k
    · exact rr
  have cf (i) : Cont (f i) :=
    (below b).branch (constC _) (constC _) (fun _ _ => ha.left _)
  have inc (i j) : ∃ k, (∀ x, f i x ≤ f k x) ∧ (∀ x, f j x ≤ f k x) := by
    obtain ⟨k,h,j⟩ := d.2 i j
    exact ⟨k,mono h,mono j⟩
  have lim (t) : Lim (fun i => f i t) (g t) := by
    by_cases u : t ≤ b
    · simp only [g,f,ite_eq_left u]
      exact (row a).lim d l
    · simp only [g,f,ite_eq_right u]
      exact ⟨fun _ => rr,fun _ h => d.1.elim h⟩
  obtain ⟨dr,lr⟩ := M.approx f cf d.1 inc cg lim
  have k : a ≤ M.G g := by
    apply ha.code cg
    intro t
    unfold g
    split
    · exact am rr (tr ‹_› by')
    · exact ha.left t
  obtain ⟨i,hi⟩ := ca _ dr lr k
  have j := hb.below (tr ba hi) (rr : b ≤ b)
  rw [M.beta (cf i)] at j
  simp only [f,ite_eq_left (rr : b ≤ b)] at j
  exact ⟨i,tr j (ha.right _)⟩

/-- A compact ceiling forces descending chains below it to stabilize. -/
theorem stops (s : Nat → D) (sm : ∀ i, M.Small (s i)) (ca : Compact (s 0))
    (dec : ∀ i j, i ≤ j → s j ≤ s i) : ∃ n, ∀ k, n ≤ k → s n ≤ s k := by
  let P (x : D) := ∃ i, s i = x
  have hs (x) (h : P x) : M.Small x := by obtain ⟨i,rfl⟩ := h; exact sm i
  obtain ⟨m,_,h,g⟩ := infimum P hs (b := s 0) ⟨0,rfl⟩
  have ma := h _ ⟨0,rfl⟩
  let p (i : Nat) (x : D) := x ≤ s i
  have low (i) : Lower (p i) := below _
  have fil (i j) : ∃ k, ∀ x, p k x → p i x ∧ p j x :=
    ⟨max i j,fun _ k => ⟨tr k (dec _ _ (Nat.le_max_left ..)),
      tr k (dec _ _ (Nat.le_max_right ..))⟩⟩
  obtain ⟨d,l⟩ := M.testLimit p low inferInstance fil ma
  have u : s 0 ≤ M.G (test m (s 0) (fun x => ∀ i, p i x)) := by
    apply (sm 0).code (tests (lowerAll low) ma)
    intro x
    unfold test
    split
    · rename_i v
      apply g _ ((sm 0).act x)
      rintro _ ⟨i,rfl⟩
      exact tr ((sm 0).right _) (v i)
    · exact (sm 0).left x
  obtain ⟨n,k⟩ := hit ca d l u
  have a := (sm n).below (tr (dec 0 n (Nat.zero_le _)) k) (rr : s n ≤ s n)
  rw [M.beta (tests (low n) ma)] at a
  simp only [test,ite_eq_left (show p n (s n) from rr)] at a
  exact ⟨n,fun j _ => tr a (h _ ⟨j,rfl⟩)⟩

end Independent.Kit
