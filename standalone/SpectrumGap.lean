import SpectrumPairs
import Uniform

/-! Smallest missing size on Scott domains. The jump after seven is sharp. -/
namespace Independent.Spectrum
open WitnessCube FiniteRange
universe u
variable {D : Type u} [Pos D] [Action D] {s : Scott D} {f : D → D}

theorem Conflict.lower (z : Conflict s f) (M : Core D) (r : Reflects D) (c : Cont f)
    {n} (h : AtMost n f) (four : 4 ≤ z.t.length) : 15 ≤ n := by
  obtain ⟨xs,len,cover⟩ := h
  obtain ⟨t⟩ := z.table M r c cover (by decide : 2 ≤ 4) four
  obtain ⟨_,⟨u⟩⟩ := reduce t z.bad.unique
  exact Nat.le_trans u.fifteen len

theorem throughFourteen [Complete D] (s : Scott D) (M : Core D) (r : Reflects D)
    (seven : SmallMaps 7 D) : SmallMaps 14 D := by
  intro f c h
  apply Classical.byContradiction
  intro no
  obtain ⟨z⟩ := conflict s M r (fewer (by decide) seven) c no
  have lt : z.t.length ≤ 3 := Nat.le_of_not_gt fun four =>
    (by decide : ¬ 15 ≤ 14) (z.lower M r c h four)
  exact missingAt (z.cube M r) lt seven

theorem throughFourteenModel [Complete D] (s : Scott D) (m : Interpretation D)
    (r : Reflects D) (seven : SmallMaps 7 D) : SmallMaps 14 D :=
  throughFourteen s (m.core (fun _ => s.bot)) r seven

def First (D : Type u) [Pos D] [Action D] (n : Nat) :=
  SmallMaps (n - 1) D ∧ ¬ SmallMaps n D

theorem gap [Complete D] (s : Scott D) (M : Core D) (r : Reflects D)
    {n} (lo : 8 ≤ n) (hi : n ≤ 14) : ¬ First D n := by
  rintro ⟨sm,no⟩
  exact no (fewer hi (throughFourteen s M r (fewer (by omega) sm)))

theorem sharp : First (Uniform.D (r := 4) (by decide)) 15 := Uniform.fifteen

end Independent.Spectrum
