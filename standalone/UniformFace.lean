import UniformGround

/-! Every face is a retract of the ground order. Transfer from the
first face to the last breaks test zero. Projection on the last face
has the same image and lies below the identity. -/
namespace Independent.Uniform.Ground
open WitnessCube FiniteRange
variable {r : Nat}

abbrev Face (r : Nat) := Cube (List.finRange r)

def read (a : Label r) (x : E r) : Face r where
  has i := x.has (layout a i)
  sub i _ := List.mem_finRange i
  miss := by
    obtain ⟨b,c,ne,hb,hc⟩ := x.miss
    by_cases q : b = a
    · subst b
      obtain ⟨i,e⟩ := (frame a).onto c (Ne.symm ne)
      exact ⟨i,List.mem_finRange _,by rwa [e]⟩
    obtain ⟨i,e⟩ := (frame a).onto b q
    exact ⟨i,List.mem_finRange _,by rwa [e]⟩

def fill (a : Label r) (q : Face r) : E r where
  has b := ∃ i, q.has i ∧ layout a i = b
  miss := by
    obtain ⟨i,_,h⟩ := q.miss
    refine ⟨a,layout a i,Ne.symm ((frame a).avoid i),?_,?_⟩
    · rintro ⟨k,_,e⟩
      exact (frame a).avoid k e
    rintro ⟨k,u,e⟩
    exact h ((frame a).inj e ▸ u)

theorem splitFace (a : Label r) (q : Face r) : read a (fill a q) = q := by
  apply Cube.ext
  intro i
  exact ⟨by rintro ⟨k,u,e⟩; exact (frame a).inj e ▸ u,fun u => ⟨i,u,rfl⟩⟩

def changeFace (a b : Label r) (x : E r) := fill b (read a x)

theorem changeMono (a b : Label r) : Mono (changeFace a b) := by
  rintro x y h t ⟨i,u,e⟩
  exact ⟨i,h _ u,e⟩

theorem changeBelow (a : Label r) (x : E r) : changeFace a a x ≤ x := by
  rintro _ ⟨i,u,rfl⟩
  exact u

theorem changeZero (h : 2 ≤ r) (a b : Label r) :
    changeFace a b (zero h) = zero h := by
  apply Pos.anti _ (least h _)
  rintro _ ⟨_,u,_⟩
  exact False.elim u

theorem changeAtom (h : 2 ≤ r) (a b : Label r) (i : Fin r) :
    changeFace a b (atom h (layout a i)) = atom h (layout b i) := by
  apply ext
  intro t
  constructor
  · rintro ⟨k,u,e⟩
    have eq : k = i := (frame a).inj u
    subst k
    exact e.symm
  intro e
  exact ⟨i,rfl,Eq.symm e⟩

theorem changeRange (a b : Label r) (x : E r) :
    Occurs (changeFace a b) x ↔ ∃ q, fill b q = x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨read a y,rfl⟩
  rintro ⟨q,rfl⟩
  exact ⟨fill a q,by rw [changeFace,splitFace]⟩

theorem changeSize (a b : Label r) : AtMost (2^r - 1) (changeFace a b) := by
  obtain ⟨xs,_,s,m⟩ := enumerate (List.nodup_finRange r)
  exact ⟨xs.map (fill b),by simp [s],fun x =>
    List.mem_map.mpr ⟨read a x,m _,rfl⟩⟩

theorem noLast (h : 2 ≤ r) (j : Fin r) :
    ¬ Rel h j (fun i => atom h (layout (Fin.last r) i)) := by
  rintro (⟨x,u⟩|⟨a,v,le,f,e⟩)
  · obtain ⟨i,_,p⟩ := (read (Fin.last r) x).miss
    exact p ((atom_le _ _ _).mp (u i))
  have ne : a ≠ Fin.last r := by
    intro eq
    rw [eq,Fin.val_last] at le
    exact Nat.not_le_of_lt j.isLt le
  obtain ⟨i,hi⟩ := (frame (Fin.last r)).onto a ne
  exact f.avoid i ((atom_inj (e i)).symm.trans hi)

theorem changeFails (h : 2 ≤ r) :
    ¬ Pres h (changeFace (0 : Label r) (Fin.last r)) := by
  intro keeps
  let j : Fin r := ⟨0,by omega⟩
  let x := fun i => atom h (layout (0 : Label r) i)
  have related : Rel h j x := .inr ⟨0,_,Nat.zero_le _,frame 0,fun _ => rfl⟩
  have result := keeps related
  apply noLast h j
  simpa only [x,changeAtom] using result

end Independent.Uniform.Ground
