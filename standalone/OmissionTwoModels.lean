import OmissionTwo
import OmissionWinners

/-! Two extra labels suffice at every rank for the uniform count.
An actual model failure outside the proposed list requires a
larger difference between the label count and shortest nonface. -/
namespace Independent.OmissionTwo
open OmissionRank OmissionWinners OmissionWinners.Label Family FiniteRange WitnessCube Spectrum
universe u
variable {m k n d : Nat}

def pad (d : Nat) (s : Fin m → Prop) (i : Label m d 0) :=
  ∃ a, s a ∧ original a = i

def padded (H : Rule m k) (d : Nat) (s : Label m d 0 → Prop) :=
  pad d (H.out (trace s))

/-- The missing old labels are disjoint from any three lost labels
in the padded input. At most k−1 old labels can be missing there. -/
theorem valid_pad (H : Rule m k) (size : m+d = k+2) :
    Valid (ground m d 0) (padded H d) where
  sub s i w := by
    obtain ⟨a,h,rfl⟩ := w
    exact H.sub _ _ h
  inc s t e i w := by
    obtain ⟨a,h,rfl⟩ := w
    exact ⟨a,H.inc (trace s) (trace t) (fun j => e (original j)) a h,rfl⟩
  cap s x y hx hy xy sx sy nx ny z hz sz zx zy := by
    apply Classical.byContradiction
    intro nz
    let q := [x,y,z]
    have nd : q.Nodup := by simp [q,xy,zx.symm,zy.symm]
    let X (i : Fin m) := (original i : Label m d 0) ∈ q
    obtain ⟨t,dt,eq⟩ := listed (List.finRange m) (List.nodup_finRange _)
      List.mem_finRange (fun i => ¬X i)
    have both : (q ++ t.map (original (k := d) (p := 0))).Nodup := by
      refine List.nodup_append.mpr ⟨nd,map_distinct dt (fun _ _ => original.inj),?_⟩
      intro i hi j hj e
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
      exact (eq a).mp ha (show original a ∈ q from e ▸ hi)
    have le := both.length_le_of_subset (l₂ := ground m d 0) (fun i _ => ground_mem i)
    rw [List.length_append,List.length_map,ground_size] at le
    have lq : q.length = 3 := rfl
    obtain ⟨a,w⟩ := H.some X t dt (by simp only [Nat.mul_zero] at le; omega)
      (fun i => (eq i).mpr)
    have sub : incl X (trace s) := by
      intro i hi
      have sq : ∀ a ∈ q, s a := by
        intro a ha
        simp only [q,List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl <;> assumption
      exact sq _ hi
    have kept : padded H d s (original a) := ⟨a,H.inc _ _ sub a w,rfl⟩
    have mem := H.sub _ _ w
    simp only [X,q,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h
    · exact nx (h ▸ kept)
    · exact ny (h ▸ kept)
    exact nz (h ▸ kept)

/-- Complement a short-input assignment, padding with up to two
unused labels so the theorem about loss two applies exactly. -/
theorem assignment (a : 2 ≤ k) (b : k ≤ m) (few : m ≤ k+2)
    (f : (skeleton a b).Fits n) : 2^k ≤ n+1 := by
  obtain ⟨C,l,len,cov⟩ := f
  obtain ⟨rows,size,all⟩ := old_cover C cov
  let d := k+2-m
  have eq : m+d = k+2 := by omega
  have le : 2^k ≤ (rows.map (pad d)).length :=
    bound ground_nd (by rw [ground_size]; simp [eq]) (valid_pad (old C) eq)
      (fun s _ => List.mem_map.mpr ⟨_,all (trace s),rfl⟩)
  rw [List.length_map,size] at le
  omega

/-- For a minimum outside the spectrum, the smallest nonface
must have at least three other labels outside it. -/
theorem large (C : Complex m) (mn : C.Minimum n) (bad : ¬ Proposed n) :
    ∃ t : List (Fin m), t.Nodup ∧ Uncovered C t ∧ 2 ≤ t.length ∧
      t.length+3 ≤ m ∧ ∀ x : Family.Subset m, Short t.length x → C.face x := by
  obtain ⟨t,nd,no,lo,hi,short⟩ := shortest C
  refine ⟨t,nd,no,lo,?_,short⟩
  by_cases few : m ≤ t.length+2
  · have le := minimum_le mn (upper C nd no)
    obtain ⟨D,xs,len,cov⟩ := mn.1
    let lift (x : (skeleton lo hi).Input) : C.Input := ⟨x.val,short _ x.property⟩
    let J : (skeleton lo hi).Assignment := {
      value := fun x => D.value (lift x)
      inc := fun _ _ sub => D.inc sub
      extensive := fun x => D.extensive (lift x) }
    have ge := assignment lo hi few (n := n) ⟨J,xs,len,fun x => cov (lift x)⟩
    exact (bad ⟨_,lo,by omega⟩).elim
  omega

/-- This uses the actual extraction theorem. No bound on the label
count of the extracted family is assumed. -/
theorem obstruction {D : Type u} [Pos D] [Action D] [Complete D]
    (s : Scott D) (M : Core D) (r : Reflects D) (two : SmallMaps 2 D)
    (f : First D n) (bad : ¬ Proposed n) :
    ∃ m, ∃ C : Complex m, C.Minimum n ∧ ∃ t : List (Fin m), t.Nodup ∧
      Uncovered C t ∧ 2 ≤ t.length ∧ t.length+3 ≤ m ∧
      ∀ x : Family.Subset m, Short t.length x → C.face x := by
  obtain ⟨m,C,mn⟩ := Family.extract s M r two f
  exact ⟨m,C,mn,large C mn bad⟩

end Independent.OmissionTwo
