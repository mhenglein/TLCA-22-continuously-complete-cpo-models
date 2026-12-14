import OmissionTwoGood

/-! Sharp count for two extra labels in every dimension. First obtain
the unrestricted theorem from the preceding dichotomy, then use that
unrestricted theorem to prove the current dichotomy. -/
namespace Independent.OmissionTwo
open WitnessCube FiniteRange Spectrum

variable {A : Type} {v u : List A} {H : (A → Prop) → A → Prop}
  {s t : A → Prop} {G J : (A → Prop) → Prop} {x y z a b : A} {k n : Nat}

def Alternative (A : Type) (n : Nat) :=
  ∀ (v : List A) (H : (A → Prop) → A → Prop) (k : Nat), v.Nodup →
    v.length ≤ n → v.length = k+2 → Valid v H →
    Many v H (Eligible H) k ∨ Plain v H (k+1)

theorem from_alternative (a : Many v H (Eligible H) k ∨ Plain v H (k+1)) :
    Plain v H k := by
  rcases a with p|p
  · exact p.weaken fun _ _ _ => trivial
  intro rows cov
  have e := p rows cov
  rw [Nat.pow_succ] at e
  omega

theorem next (prev : Alternative A n) : Basic A (n+1) := by
  classical
  intro v H k nd size len h
  cases k with
  | zero => exact Many.start (s := fun i => i ∈ v) (fun _ hi => hi) trivial
  | succ k =>
    obtain ⟨x,hx⟩ : ∃ x, x ∈ v := by
      cases v with
      | nil => simp at len
      | cons i l => exact ⟨i,List.mem_cons_self⟩
    have l : (v.erase x).length = k+2 := by rw [List.length_erase_of_mem hx]; omega
    have m : (v.erase x).length ≤ n := by omega
    have neg := from_alternative
      (prev _ _ _ (nd.erase x) m l (h.restrict List.erase_subset))
    rcases prev _ _ _ (nd.erase x) m l (h.project nd x) with r | r
    · exact Many.split h nd hx neg r (fun _ _ _ => trivial)
        (fun _ sv el => ⟨trivial,h.lift nd hx sv el⟩)
    exact Many.fromPos hx r (fun _ _ _ => trivial)

theorem complete (basic : Basic A n) : Alternative A n := by
  intro v H k nd size len h
  by_cases bad : HasBad v H
  · exact .inl (restricted basic nd size len h bad)
  right
  cases v with
  | nil => simp at len
  | cons a t =>
    have eq : t.length = k+1 := by simp at len; omega
    rw [← eq]
    exact half nd h bad

theorem all_sizes (A : Type) (n : Nat) : Alternative A n := by
  induction n with
  | zero =>
    intro v H k _ size len
    omega
  | succ n ih => exact complete (next ih)

/-- Either the eligible inputs alone supply the sharp count or
the complete image supplies at least double that count. -/
theorem dichotomy (nd : v.Nodup) (len : v.length = k+2) (h : Valid v H) :
    Many v H (Eligible H) k ∨ Plain v H (k+1) :=
  all_sizes A v.length v H k nd (Nat.le_refl _) len h

theorem bound (nd : v.Nodup) (len : v.length = k+2) (h : Valid v H)
    {rows : List (A → Prop)} (cov : ∀ s, On v s → H s ∈ rows) :
    2^k ≤ rows.length :=
  from_alternative (dichotomy nd len h) rows (fun s sv _ => cov s sv)

end Independent.OmissionTwo
