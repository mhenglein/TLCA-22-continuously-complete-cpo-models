import SevenMoves

/-! The four unordered triples have strictly nested sets of tests.
Conjugating three particular arrows forces the complementary labels to
remain in order. This argument does not assume preservation of test names. -/
namespace Independent.Seven.Ground
attribute [local simp] le_order

def rank : Label → Nat
  | .A => 3 | .B => 2 | .C => 1 | .D => 0

def Four (i j k l : Label) :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

theorem support (x : E) :
    ∃ i j : Label, ∀ t, atom t ≤ x → t = i ∨ t = j := by
  have aux : ∀ (i j t : Label), atom t ≤ pair i j → t = i ∨ t = j := by
    intro i j t
    cases i <;> cases j <;> cases t <;> simp [atom,pair,order]
  have point (i) : ∃ p q, ∀ t, atom t ≤ atom i → t = p ∨ t = q :=
    ⟨i,i,fun _ h => .inl (atom_inj ((below_atom h).resolve_left (atom_ne_zero _)))⟩
  cases x
  · exact ⟨.A,.B,fun t h => ((atom_ne_zero t) (Pos.anti h (least _))).elim⟩
  · exact point .A
  · exact point .B
  · exact point .C
  · exact point .D
  · exact ⟨.A,.B,aux .A .B⟩
  · exact ⟨.A,.C,aux .A .C⟩
  · exact ⟨.A,.D,aux .A .D⟩
  · exact ⟨.B,.C,aux .B .C⟩
  · exact ⟨.B,.D,aux .B .D⟩
  · exact ⟨.C,.D,aux .C .D⟩

private theorem excludes {i j k l} (q : Four i j k l) :
    ¬ Triple (atom i) (atom j) (atom k) := by
  rintro ⟨x,p,u,v⟩
  obtain ⟨s,t,h⟩ := support x
  obtain ⟨ij,ik,_,jk,_,_⟩ := q
  have hp := h _ p
  have hu := h _ u
  have hv := h _ v
  grind

private theorem flag {i j k l} (h : Four i j k l) (n : Fin 3) :
    Perm (triple n).1 (triple n).2.1 (triple n).2.2 (atom i) (atom j) (atom k) ↔
    rank l = n.val := by
  have v : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  unfold Four at h
  cases i <;> cases j <;> cases k <;> cases l <;> simp at h
  all_goals rcases v with rfl|rfl|rfl <;> simp [Perm,atom,triple,rank]

theorem profile {i j k l} (q : Four i j k l) (n : Fin 3) :
    groundTests.rel n (atom i) (atom j) (atom k) ↔ rank l ≤ n.val := by
  change Triple _ _ _ ∨ Special _ _ _ _ ↔ _
  rw [or_iff_right (excludes q)]
  constructor
  · rintro ⟨m,mn,h⟩
    rw [(flag q m).mp h]
    exact mn
  intro h
  exact ⟨⟨rank l,by omega⟩,h,(flag q _).mpr rfl⟩

private theorem permRank {s t : Label}
    (h : ∀ n : Fin 3, rank s ≤ n.val → rank t ≤ n.val) : rank t ≤ rank s := by
  have v : rank t ≤ 3 := by cases t <;> decide
  by_cases k : rank s < 3
  · exact h ⟨rank s,k⟩ (Nat.le_refl _)
  omega

theorem fourFixed {i j k l} (q : Four i j k l)
    (h₁ : ∀ n, groundTests.rel n (atom j) (atom k) (atom l) →
                groundTests.rel n (atom i) (atom k) (atom l))
    (h₂ : ∀ n, groundTests.rel n (atom i) (atom k) (atom l) →
                groundTests.rel n (atom i) (atom j) (atom l))
    (h₃ : ∀ n, groundTests.rel n (atom i) (atom j) (atom l) →
                groundTests.rel n (atom i) (atom j) (atom k)) :
    i = .A ∧ j = .B ∧ k = .C ∧ l = .D := by
  obtain ⟨ij,ik,il,jk,jl,kl⟩ := q
  have a₁ : Four j k l i := ⟨jk,jl,ij.symm,kl,ik.symm,il.symm⟩
  have a₂ : Four i k l j := ⟨ik,il,ij,kl,jk.symm,jl.symm⟩
  have a₃ : Four i j l k := ⟨ij,il,ik,jl,jk,kl.symm⟩
  have a₄ : Four i j k l := ⟨ij,ik,il,jk,jl,kl⟩
  have x : rank j ≤ rank i := permRank fun n t =>
    (profile a₂ n).mp (h₁ n ((profile a₁ n).mpr t))
  have y : rank k ≤ rank j := permRank fun n t =>
    (profile a₃ n).mp (h₂ n ((profile a₂ n).mpr t))
  have z : rank l ≤ rank k := permRank fun n t =>
    (profile a₄ n).mp (h₃ n ((profile a₃ n).mpr t))
  have inj : ∀ {p q : Label}, rank p = rank q → p = q := by
    intro p q; cases p <;> cases q <;> decide
  have v : rank i ≤ 3 := by cases i <;> decide
  have u := mt inj ij
  have w := mt inj jk
  have r := mt inj kl
  exact ⟨inj (show rank i = 3 by omega),inj (show rank j = 2 by omega),
    inj (show rank k = 1 by omega),inj (show rank l = 0 by omega)⟩

end Independent.Seven.Ground
