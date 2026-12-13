import UniformGround

/-! The partial transpositions used by the uniform ground rigidity argument.

`move a b` first deletes `a` from a point and then applies the transposition
of `a` and `b`.  Thus a frame missing `a` is sent to a frame missing `b`.
The map preserves the `Rel` tests whenever `b` has passed no later than `a`.
-/
namespace Independent.Uniform.Ground
open FiniteRange
variable {r : Nat}

def swapLabel (a b c : Label r) : Label r :=
  if c = a then b else if c = b then a else c

theorem swap_eq_a_iff {a b c : Label r} (ne : a ≠ b) :
    swapLabel a b c = a ↔ c = b := by
  classical
  by_cases ca : c = a
  · subst c
    have nba : b ≠ a := Ne.symm ne
    simp_all [swapLabel]
  · by_cases cb : c = b
    · subst c
      simp_all [swapLabel]
    · simp [swapLabel, ca, cb]

theorem swap_eq_b_iff {a b c : Label r} (ne : a ≠ b) :
    swapLabel a b c = b ↔ c = a := by
  classical
  by_cases ca : c = a
  · subst c
    simp_all [swapLabel]
  · by_cases cb : c = b
    · subst c
      simp_all [swapLabel]
    · simp [swapLabel, ca, cb]

theorem swap_involutive {a b : Label r} (ne : a ≠ b) (c : Label r) :
    swapLabel a b (swapLabel a b c) = c := by
  classical
  have nbe : b ≠ a := Ne.symm ne
  by_cases ca : c = a
  · subst c
    simp_all [swapLabel]
  · by_cases cb : c = b
    · subst c
      simp_all [swapLabel]
    · simp [swapLabel, ca, cb]

theorem swap_injective {a b : Label r} (ne : a ≠ b) :
    Function.Injective (swapLabel a b) := by
  intro c d e
  calc
    c = swapLabel a b (swapLabel a b c) := (swap_involutive ne c).symm
    _ = swapLabel a b (swapLabel a b d) := congrArg (swapLabel a b) e
    _ = d := swap_involutive ne d

theorem swap_eq_other_iff {a b c d : Label r} (_ne : a ≠ b)
    (ca : c ≠ a) (cb : c ≠ b) :
    swapLabel a b d = c ↔ d = c := by
  classical
  by_cases da : d = a
  · subst d
    have hswap : swapLabel a b a = b := by simp [swapLabel]
    constructor
    · intro e
      exact (cb (hswap ▸ e).symm).elim
    · intro e
      exact (ca e.symm).elim
  · by_cases db : d = b
    · subst d
      have hswap : swapLabel a b b = a := by simp [swapLabel]
      constructor
      · intro e
        exact (ca (hswap ▸ e).symm).elim
      · intro e
        exact (cb e.symm).elim
    · simp [swapLabel, da, db]

theorem move_miss (a b : Label r) (x : E r) :
    ∃ p q, p ≠ q ∧
      ¬(p ≠ b ∧ x.has (swapLabel a b p)) ∧
      ¬(q ≠ b ∧ x.has (swapLabel a b q)) := by
  classical
  rcases x.miss with ⟨p,q,pq,hp,hq⟩
  by_cases eab : a = b
  · subst b
    by_cases epa : p = a
    · have qna : q ≠ a := by
        intro e
        exact pq (epa.trans e.symm)
      refine ⟨a,q,?_,?_,?_⟩
      · exact fun e => pq (epa.trans e)
      · intro e
        exact e.1 rfl
      · intro e
        have e' := e.2
        rw [show swapLabel a a q = q by simp [swapLabel, qna]] at e'
        exact hq e'
    · have pna : p ≠ a := epa
      refine ⟨a,p,?_,?_,?_⟩
      · intro e
        exact (pna e.symm).elim
      · intro e
        exact e.1 rfl
      · intro e
        have e' := e.2
        rw [show swapLabel a a p = p by simp [swapLabel, pna]] at e'
        exact hp e'
  · by_cases epa : p = a
    · have qna : q ≠ a := by
        intro e
        exact pq (epa.trans e.symm)
      refine ⟨b,swapLabel a b q,?_,?_,?_⟩
      · intro e
        apply pq
        have hqa : q = a :=
          (swap_eq_b_iff (c := q) eab).mp e.symm
        exact epa.trans hqa.symm
      · intro e
        exact e.1 rfl
      · intro e
        have e' := e.2
        rw [swap_involutive eab q] at e'
        exact hq e'
    · have pna : p ≠ a := epa
      refine ⟨b,swapLabel a b p,?_,?_,?_⟩
      · intro e
        apply pq
        have hpa : p = a :=
          (swap_eq_b_iff (c := p) eab).mp e.symm
        exact (epa hpa).elim
      · intro e
        exact e.1 rfl
      · intro e
        have e' := e.2
        rw [swap_involutive eab p] at e'
        exact hp e'

def move (a b : Label r) (x : E r) : E r :=
  ⟨fun c => c ≠ b ∧ x.has (swapLabel a b c), move_miss a b x⟩

theorem move_mono (a b : Label r) : Mono (move a b) := by
  intro x y h c hc
  exact ⟨hc.1, h _ hc.2⟩

def face (a b : Label r) (ne : a ≠ b) : E r :=
  ⟨fun c => c ≠ a ∧ c ≠ b, ⟨a,b,ne,by simp,by simp⟩⟩

theorem atom_face (h : 2 ≤ r) {a b c : Label r} (ne : a ≠ b)
    (ca : c ≠ a) (cb : c ≠ b) : atom h c ≤ face a b ne := by
  intro d hd
  change d = c at hd
  subst d
  exact ⟨ca, cb⟩

theorem move_atom_a (h : 2 ≤ r) {a b : Label r} (ne : a ≠ b) :
    move a b (atom h a) = zero h := by
  apply ext
  intro c
  change (c ≠ b ∧ swapLabel a b c = a) ↔ False
  rw [swap_eq_a_iff ne]
  simp

theorem move_atom_of_ne_a (h : 2 ≤ r) {a b c : Label r} (ne : a ≠ b)
    (ca : c ≠ a) : move a b (atom h c) = atom h (swapLabel a b c) := by
  apply ext
  intro d
  change (d ≠ b ∧ swapLabel a b d = c) ↔ d = swapLabel a b c
  constructor
  · intro hd
    have e := congrArg (swapLabel a b) hd.2
    rw [swap_involutive ne d] at e
    exact e
  · intro hd
    subst d
    refine ⟨?_,?_⟩
    · intro e
      apply ca
      exact (swap_eq_b_iff (c := c) ne).mp e
    · rw [swap_involutive ne c]

theorem frame_swap {a b : Label r} (ne : a ≠ b) {v : Fin r → Label r}
    (hv : Frame a v) : Frame b (fun i => swapLabel a b (v i)) := by
  constructor
  · intro i k e
    apply hv.inj
    apply (swap_injective ne)
    exact e
  · intro i e
    apply hv.avoid i
    exact (swap_eq_b_iff (c := v i) ne).mp e
  · intro c hc
    obtain ⟨i,hi⟩ := hv.onto (swapLabel a b c) (by
      intro e
      apply hc
      exact (swap_eq_a_iff (c := c) ne).mp e)
    refine ⟨i,?_⟩
    rw [hi, swap_involutive ne c]

theorem move_pres (h : 2 ≤ r) {a b : Label r} (ne : a ≠ b)
    (ord : b.val ≤ a.val) : Pres h (move a b) := by
  intro j x hx
  rcases hx with hx | ⟨c,v,hcj,hv,hx⟩
  · rcases hx with ⟨z,hz⟩
    exact .inl ⟨move a b z, fun i => move_mono a b (hz i)⟩
  · by_cases ca : c = a
    · subst c
      refine .inr ⟨b, (fun i => swapLabel a b (v i)), ?_, frame_swap ne hv, ?_⟩
      · omega
      · intro i
        change move a b (x i) = _
        rw [hx i, move_atom_of_ne_a h ne (hv.avoid i)]
    · by_cases cb : c = b
      · subst c
        refine .inl ⟨face a b ne,?_⟩
        intro i
        change move a b (x i) ≤ face a b ne
        rw [hx i]
        by_cases ti : v i = a
        · subst ti
          rw [move_atom_a h ne]
          exact least h _
        · rw [move_atom_of_ne_a h ne ti]
          apply atom_face h ne
          · intro e
            apply hv.avoid i
            exact (swap_eq_a_iff (c := v i) ne).mp e
          · intro e
            apply ti
            exact (swap_eq_b_iff (c := v i) ne).mp e
      · refine .inl ⟨face b c (by exact fun e => cb e.symm),?_⟩
        intro i
        change move a b (x i) ≤ face b c _
        rw [hx i]
        by_cases ti : v i = a
        · subst ti
          rw [move_atom_a h ne]
          exact least h _
        · rw [move_atom_of_ne_a h ne ti]
          apply atom_face h (by exact fun e => cb e.symm)
          · intro e
            apply ti
            exact (swap_eq_b_iff (c := v i) ne).mp e
          · intro e
            apply hv.avoid i
            exact (swap_eq_other_iff (d := v i) ne ca cb).mp e

end Independent.Uniform.Ground
