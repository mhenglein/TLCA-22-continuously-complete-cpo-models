import LayerBound

/-! Count entries by their trace on a list W. The weight depends only
on the number of chosen labels. No ordering or decidability on A is used. -/
namespace Independent.Spectrum
open FiniteRange
universe u
variable {A D : Type u}

/-- Sum a weight over all subsets of n labels, starting with j chosen. -/
def binSum (f : Nat → Nat) : Nat → Nat → Nat
  | 0, j => f j
  | n+1, j => binSum f n j + binSum f n (j+1)

theorem traceCount (l : List D) (W : List A) (d : W.Nodup)
    (R : A → D → Prop) (f : Nat → Nat)
    (each : ∀ T : List A, T.Nodup → T ⊆ W →
      f T.length ≤ tot l (fun v => one (∀ i, i ∈ W → (R i v ↔ i ∈ T)))) :
    binSum f W.length 0 ≤ l.length := by
  let P (U T : List A) (v : D) := ∀ i, i ∈ W → i ∉ U → (R i v ↔ i ∈ T)
  have go (U : List A) (du : U.Nodup) (su : U ⊆ W) (T : List A) (dt : T.Nodup)
      (st : T ⊆ W) (sep : ∀ i, i ∈ U → i ∉ T) :
      binSum f U.length T.length ≤ tot l (fun v => one (P U T v)) := by
    induction U generalizing T with
    | nil =>
      simp only [List.length_nil,binSum,P,List.not_mem_nil,not_false_eq_true,true_implies]
      exact each T dt st
    | cons a U ih =>
      obtain ⟨na,dU⟩ := List.nodup_cons.mp du
      obtain ⟨hw,sU⟩ := List.cons_subset.mp su
      have nt := sep a (by simp)
      have s i hi := sep i (List.mem_cons_of_mem a hi)
      have t : ∀ i, i ∈ U → i ∉ a :: T := by
        intro i hi e
        rcases List.mem_cons.mp e with rfl | h
        · exact na hi
        exact s i hi h
      have b := Nat.add_le_add (ih dU sU T dt st s)
        (ih dU sU (a :: T) (List.nodup_cons.mpr ⟨nt,dt⟩) (List.cons_subset.mpr ⟨hw,st⟩) t)
      rw [List.length_cons,← sumPlus] at b
      apply Nat.le_trans b
      apply sumLe
      intro v _
      by_cases h : P U T v
      · have q : ¬ P U (a :: T) v := fun p => nt ((h a hw na).mp
          ((p a hw na).mpr (by simp)))
        have y : P (a :: U) T v := fun i hi n =>
          h _ hi (fun e => n (List.mem_cons_of_mem a e))
        simp [one,h,q,y]
      by_cases g : P U (a :: T) v
      · have y : P (a :: U) T v := by
          intro i hi n
          have e := g i hi (fun k => n (List.mem_cons_of_mem a k))
          have ne : i ≠ a := fun k => n (List.mem_cons.mpr (.inl k))
          simpa [ne] using e
        simp [one,h,g,y]
      simp [one,h,g]
  have b := go W d (List.Subset.refl _) [] (by simp) (by simp) (by simp)
  exact Nat.le_trans b (by rw [card]; exact List.length_filter_le _ _)

/-- Contributions of an input, its two one-label extensions and a pair. -/
def allowance (b j : Nat) : Nat :=
  if b < j then 0 else if b = j then 1 else if b = j+1 then 3 else 4

namespace Reduced
variable [Pos D] {xs : List D} {ys : List A} {r : Nat} (t : Reduced r xs ys)

noncomputable def support (v : D) := tot ys (fun i => one (t.atom i ≤ v))
noncomputable def holes (v : D) := select ys (fun i => ¬ t.atom i ≤ v)

theorem holeCount (v : D) : t.support v + (t.holes v).length = ys.length :=
  complement ys (fun i => t.atom i ≤ v)

theorem holeBound (u) (a : u ⊆ ys) (b : u.length < r) :
    r ≤ u.length + (t.holes (t.val u)).length := by
  have := t.cap u a b
  have e := t.holeCount (t.val u)
  unfold support at e
  omega

/-- A pair has largest possible support and misses at most one endpoint
inside this support. Membership refers to this particular value. -/
structure Rich (w : D) : Prop where
  pair : t.PairOut w
  size : (t.holes w).length + 2 = r
  many : ∀ i, i ∈ ys → t.atom i ≤ w → ¬ t.PairAt w i →
    ∀ j, j ∈ ys → t.atom j ≤ w → ¬ t.PairAt w j → j = i

def Trace (w : D) (T : List A) (v : D) :=
  ∀ i, i ∈ t.holes w → (t.atom i ≤ v ↔ i ∈ T)

variable {t} {w : D} {T : List A}

/-- Covering the pair support needs both available slots. At equality
there is no room for a further outside label. -/
theorem fullTrace (hw : (t.holes w).length + 2 = r) (nd : T.Nodup)
    (sub : T ⊆ t.holes w) {u : List A} (s : u ⊆ ys) (len : u.length < r)
    (inc : T ⊆ u) (b : u.length ≤ T.length + 2)
    (all : ∀ i, i ∈ ys → t.atom i ≤ w → t.atom i ≤ t.val u) :
    u.length = T.length + 2 ∧ t.Trace w T (t.val u) := by
  let H := t.holes (t.val u)
  have dis (i) (h : i ∈ T) : i ∉ H := fun m =>
    (selected.mp m).2 (t.up _ s len i (inc h))
  have d : (T ++ H).Nodup := List.nodup_append.mpr
    ⟨nd,selectedND t.nd,fun i hi j hj e => dis i hi (e.symm ▸ hj)⟩
  have small : T ++ H ⊆ t.holes w := by
    intro i m
    rcases List.mem_append.mp m with m | m
    · exact sub m
    obtain ⟨a,n⟩ := selected.mp m
    exact selected.mpr ⟨a,fun g => n (all i a g)⟩
  have h : r ≤ u.length + H.length := t.holeBound u s len
  have c := count d (ys := t.holes w) (fun _ m => small m)
  rw [List.length_append] at c
  refine ⟨by omega,?_⟩
  intro i hi
  refine ⟨fun g => ?_,fun a => t.up _ s len i (inc a)⟩
  apply Classical.byContradiction
  intro n
  have no : i ∉ T ++ H := fun m =>
    (List.mem_append.mp m).elim n (fun e => (selected.mp e).2 g)
  have e := count (List.nodup_cons.mpr ⟨no,d⟩) (ys := t.holes w)
    (fun _ m => (List.cons_subset.mpr ⟨hi,small⟩) m)
  rw [List.length_cons,List.length_append] at e
  omega

end Reduced
end Independent.Spectrum
