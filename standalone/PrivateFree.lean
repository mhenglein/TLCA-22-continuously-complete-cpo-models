import TraceBound

/-! A free set of size one less than the rank gives a full negative
branch. The positive branch only needs the preceding rank bound. -/
namespace PrivateFree

variable {A X : Type}

/-- Lists code sets by membership. Short lists with the same members have
the same row by monotonicity in both directions. -/
structure Table (k : Nat) (C : List A → A → Bool) : Prop where
  ext : ∀ s, s.length < k → ∀ a ∈ s, C s a = true
  mono : ∀ s t, s ⊆ t → s.length < k → t.length < k →
    ∀ a, C s a = true → C t a = true
  proper : ∀ s, s.length < k → ∃ a, C s a = false

/-- Each row occurs somewhere on the output list. Repetitions are allowed. -/
def Cover (k : Nat) (C : List A → A → Bool) (bit : A → X → Bool) (xs : List X) :=
  ∀ s, s.length < k → ∃ x ∈ xs, ∀ a, bit a x = C s a

def Free [DecidableEq A] (C : List A → A → Bool) (w : List A) :=
  ∀ a ∈ w, C (w.erase a) a = false

/-- Realizing every trace gives a decision tree in any order on the labels. -/
theorem traces [DecidableEq A] (w : List A) (nd : w.Nodup)
    (bit : A → X → Bool) (xs : List X)
    (h : ∀ q : A → Bool, ∃ x ∈ xs, ∀ a ∈ w, bit a x = q a) :
    TraceBound.tree bit w.length xs := by
  induction w generalizing xs with
  | nil =>
    obtain ⟨x,hx,_⟩ := h (fun _ => false)
    exact List.ne_nil_of_mem hx
  | cons i w ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp nd
    have branch (q : A → Bool) (b : Bool) :
        ∃ x ∈ xs, bit i x = b ∧ ∀ a ∈ w, bit a x = q a := by
      obtain ⟨x,hx,e⟩ := h (fun a => if a = i then b else q a)
      refine ⟨x,hx,by simpa using e i (by simp),?_⟩
      intro a ha
      have ne : a ≠ i := by rintro rfl; exact hi ha
      simpa [ne] using e a (List.mem_cons_of_mem _ ha)
    refine ⟨i,ih hn _ ?_,ih hn _ ?_⟩
    · intro q
      obtain ⟨x,hx,b,e⟩ := branch q true
      exact ⟨x,List.mem_filter.mpr ⟨hx,b⟩,e⟩
    · intro q
      obtain ⟨x,hx,b,e⟩ := branch q false
      exact ⟨x,List.mem_filter.mpr ⟨hx,by simp [b]⟩,e⟩

/-- For any label i, the branch containing it is itself a
covered table on the remaining labels. -/
theorem positive {k : Nat} {C : List A → A → Bool} (tab : Table (k+1) C)
    {bit : A → X → Bool} {xs : List X} (cov : Cover (k+1) C bit xs) (i : A) :
    ∃ g : List {a : A // a ≠ i} → {a : A // a ≠ i} → Bool,
      Table k g ∧ Cover k g (fun a x => bit a.val x) (xs.filter (bit i)) := by
  let lift (s : List {a : A // a ≠ i}) := i :: s.map Subtype.val
  have len (s) (h : s.length < k) : (lift s).length < k+1 := by simpa [lift] using h
  have mem (s) (a : {a : A // a ≠ i}) (ha : a ∈ s) : a.val ∈ lift s :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
  refine ⟨fun s a => C (lift s) a.val,⟨?_,?_,?_⟩,?_⟩
  · exact fun s hs a ha => tab.ext _ (len s hs) _ (mem s a ha)
  · intro s t sub hs ht a ha
    apply tab.mono _ _ _ (len s hs) (len t ht) _ ha
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_cons_self
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact mem _ _ (sub hx)
  · intro s hs
    obtain ⟨a,ha⟩ := tab.proper _ (len s hs)
    have ne : a ≠ i := by
      rintro rfl
      rw [tab.ext _ (len s hs) _ List.mem_cons_self] at ha
      contradiction
    exact ⟨⟨a,ne⟩,ha⟩
  · intro s hs
    obtain ⟨x,hx,e⟩ := cov _ (len s hs)
    have yes := (e i).trans (tab.ext _ (len s hs) _ List.mem_cons_self)
    exact ⟨x,List.mem_filter.mpr ⟨hx,yes⟩,fun a => e a.val⟩

/-- The smaller-rank bound is an explicit hypothesis. No normalization
of the table, endpoint assumptions or global shattering are required. -/
theorem step [DecidableEq A] {C : List A → A → Bool} {w : List A}
    (nd : w.Nodup) (free : Free C w) (tab : Table (w.length+1) C)
    {bit : A → X → Bool} {xs : List X} (cov : Cover (w.length+1) C bit xs)
    (prev : ∀ i : A, ∀ g : List {a : A // a ≠ i} → {a : A // a ≠ i} → Bool,
      Table w.length g → ∀ ys : List X, Cover w.length g (fun a x => bit a.val x) ys →
      2^w.length ≤ ys.length+1) :
    2^(w.length+1) ≤ xs.length+1 := by
  obtain ⟨i,hi⟩ := tab.proper w (Nat.lt_succ_self _)
  obtain ⟨g,tg,cg⟩ := positive tab cov i
  have pos := prev i g tg _ cg
  have neg := TraceBound.treeCount bit _ _ (traces w nd bit (xs.filter (fun x => !(bit i x))) (by
    intro q
    have short : (w.filter q).length < w.length+1 :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    obtain ⟨x,hx,e⟩ := cov _ short
    have absent : bit i x = false := by
      rw [e]
      cases b : C (w.filter q) i with
      | false => rfl
      | true =>
        have := tab.mono _ w (fun _ hj => (List.mem_filter.mp hj).1) short (Nat.lt_succ_self _) _ b
        simp [hi] at this
    refine ⟨x,List.mem_filter.mpr ⟨hx,by simp [absent]⟩,?_⟩
    intro a ha
    rw [e]
    cases b : q a with
    | true => exact tab.ext _ short _ (List.mem_filter.mpr ⟨ha,b⟩)
    | false =>
      have sub : w.filter q ⊆ w.erase a := by
        intro j hj
        obtain ⟨hj,bj⟩ := List.mem_filter.mp hj
        have ne : j ≠ a := by rintro rfl; simp [b] at bj
        exact (List.mem_erase_of_ne ne).mpr hj
      have len : (w.erase a).length < w.length+1 := by
        rw [List.length_erase_of_mem ha]; omega
      cases c : C (w.filter q) a with
      | false => rfl
      | true =>
        have := tab.mono _ _ sub short len _ c
        simp [free a ha] at this))
  have sum : (xs.filter (bit i)).length + (xs.filter (fun x => !(bit i x))).length =
      xs.length := by
    clear pos neg cov cg
    induction xs with
    | nil => rfl
    | cons a xs ih => cases e : bit i a <;> simp [e] <;> omega
  rw [Nat.pow_succ]
  omega

end PrivateFree
