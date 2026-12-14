import OmissionTwoTreeAll
import OmissionTwoModels

/-! Count actual omissions at rank k+1 on at most k+3 labels.
The branch and interval statements allow arbitrary lists of points. -/
namespace Independent.OmissionTwo
open WitnessCube FiniteRange Spectrum

variable {A : Type} {v u : List A} {H K : (A → Prop) → A → Prop}
  {s t : A → Prop} {G J F : (A → Prop) → Prop} {x y z a b : A} {k n : Nat}

theorem Tree.witness (p : Tree v H G k) : ∃ s, On v s ∧ G s := by
  induction p with
  | start sv sat => exact ⟨_,sv,sat⟩
  | ask _ _ _ _ no _ =>
    obtain ⟨s,sv,g,_⟩ := no
    exact ⟨s,sv,g⟩

theorem negative (nd : v.Nodup) (len : v.length = k+3) (h : Valid v H) (hx : x ∈ v) :
    Tree v H (fun s => ¬s x) k := by
  classical
  have l : (v.erase x).length = k+2 := by rw [List.length_erase_of_mem hx]; omega
  exact ((forced (nd.erase x) l (h.restrict List.erase_subset)).absent nd
    (J := fun _ => True) (fun _ _ _ => trivial)).weaken (fun _ _ w => w.2)

noncomputable def member (x : A) (r : A → Prop) : Bool := by
  classical
  exact decide (r x)

/-- Any list meeting all intervals has the required counts on
both sides of a viable first question. -/
theorem branches (nd : v.Nodup) (len : v.length = k+3) (h : Valid v H) (hx : x ∈ v)
    (vx : Viable v H k x) (rows : List (A → Prop))
    (cov : ∀ s, On v s → ∃ r ∈ rows, incl (H s) r ∧ incl r s) :
    2^k ≤ (rows.filter (member x)).length ∧
    2^k ≤ (rows.filter (fun r => !(member x r))).length := by
  classical
  constructor
  · apply vx.count
    intro s sv win
    obtain ⟨r,mem,l,u⟩ := cov _ sv
    exact ⟨r,List.mem_filter.mpr ⟨mem,by simp [member,l x win]⟩,l,u⟩
  apply (negative nd len h hx).count
  intro s sv absent
  obtain ⟨r,mem,l,u⟩ := cov _ sv
  have off : ¬r x := fun w => absent (u x w)
  exact ⟨r,List.mem_filter.mpr ⟨mem,by simp [member,off]⟩,l,u⟩

open OmissionRank OmissionWinners OmissionWinners.Label Family
variable {m d : Nat} {lo : 2 ≤ k+1} {hi : k+1 ≤ m}
  {C : (skeleton lo hi).Assignment} {xs : List (Family.Subset m)}

def Enough (k : Nat) (xs : List (Family.Subset m)) (i : Fin m) :=
  2^k ≤ (xs.filter (fun x => !(contains i x))).length

/-- Every nonempty output is the complement of an actual assignment value. -/
theorem old_row {X : Fin m → Prop} {i : Fin m} (w : (old C).out X i) :
    ∃ z, ¬(C.value z).has i ∧ (fun j => ¬(C.value z).has j) = (old C).out X := by
  obtain ⟨y,s,miss⟩ := w
  have sub : ∀ i, ¬X i → y.val.has i :=
    fun i hi => Classical.byContradiction fun e => hi (s i e)
  let z : (skeleton lo hi).Input :=
    ⟨⟨fun i => ¬X i,fun _ _ => List.mem_finRange _,by
      obtain ⟨i,h,e⟩ := y.val.miss
      exact ⟨i,h,fun no => e (sub _ no)⟩⟩,(skeleton lo hi).down sub y.property⟩
  have le (u : (skeleton lo hi).Input) (su : ∀ j, ¬u.val.has j → X j) :
      z.val ≤ u.val := fun j hj => Classical.byContradiction fun no => hj (su j no)
  refine ⟨z,fun h => miss (C.inc (le y s) _ h),?_⟩
  funext j
  apply propext
  constructor
  · exact fun w => ⟨z,fun _ h => Classical.byContradiction h,w⟩
  rintro ⟨u,su,w⟩
  exact fun no => w (C.inc (le u su) _ no)

theorem enough_of_root (cov : Covers xs C.value) (i : Fin m)
    (p : Viable (ground m d 0) (padded (old C) d) k (original i)) : Enough k xs i := by
  let rows := (xs.filter (fun x => !(contains i x))).map
    (fun y => pad d (fun j => ¬y.has j))
  have bound : 2^k ≤ rows.length := by
    apply p.count
    rintro s _ ⟨j,w,t⟩
    have ij : j = i := original.inj t
    subst j
    obtain ⟨z,nz,eq⟩ := old_row w
    have skip : (!(contains i (C.value z))) = true := by
      cases e : contains i (C.value z) with
      | false => rfl
      | true => exact (nz ((contains_iff _ _).mp e)).elim
    have mem : padded (old C) d s ∈ rows :=
      List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨cov z,skip⟩,congrArg (pad d) eq⟩
    exact ⟨_,mem,fun _ => id,by
      rintro a ⟨b,r,rfl⟩
      exact (old C).sub _ _ r⟩
  simpa only [rows,Enough,List.length_map] using bound

/-- The one-label assertion of OmissionRank in the range m ≤ k+3,
where the assignment rank is k+1. Padding cannot produce a viable
dummy root because a dummy never survives. -/
theorem one_label (few : m ≤ k+3) (cov : Covers xs C.value) :
    ∃ i, 2^k ≤ (xs.filter (fun x => !(contains i x))).length := by
  let d := k+3-m
  have eq : m+d = k+1+2 := by omega
  have h := valid_pad (old C) eq
  have len : (ground m d 0).length = k+3 := by rw [ground_size]; simp; omega
  obtain ⟨a,_,p⟩ := available ground_nd len h
  obtain ⟨_,_,i,_,rfl⟩ := p.witness
  exact ⟨i,enough_of_root cov i p⟩

/-- Among any three original labels at least one reaches the target.
The quantifiers allow any covering list, including repetitions. -/
theorem among_three (few : m ≤ k+3) (cov : Covers xs C.value)
    (i j l : Fin m) (ij : i ≠ j) (li : l ≠ i) (lj : l ≠ j) :
    Enough k xs i ∨ Enough k xs j ∨ Enough k xs l := by
  let d := k+3-m
  have eq : m+d = k+1+2 := by omega
  have h := valid_pad (old C) eq
  have len : (ground m d 0).length = k+3 := by rw [ground_size]; simp; omega
  have t := third_root ground_nd len h
    (ground_mem (original i)) (ground_mem (original j)) (fun e => ij (original.inj e))
    (ground_mem (original l)) (fun e => li (original.inj e)) (fun e => lj (original.inj e))
  exact t.imp (enough_of_root cov i) (Or.imp (enough_of_root cov j) (enough_of_root cov l))

end Independent.OmissionTwo
