import FamilyStage

/-! The first coordinate is a face, the second an arbitrary proper
subset. All orders and bounded joins are coordinatewise. -/
namespace Independent.Family
open WitnessCube FiniteRange
variable {m : Nat}

structure Cell (A : Complex m) where
  left : A.Input
  right : Subset m

namespace Cell
variable {A : Complex m}

instance : Pos (Cell A) where
  le a b := a.left.val ≤ b.left.val ∧ a.right ≤ b.right
  refl _ := ⟨rr,rr⟩
  trans h k := ⟨tr h.1 k.1,tr h.2 k.2⟩
  anti := by
    intro a b h k
    have p : a.left = b.left := Subtype.ext (Pos.anti h.1 k.1)
    have q : a.right = b.right := Pos.anti h.2 k.2
    cases a; cases b
    exact congr (congrArg Cell.mk p) q

theorem finite (A : Complex m) : ∃ xs : List (Cell A), ∀ x, x ∈ xs := by
  classical
  obtain ⟨xs,_,_,all⟩ := enumerate (List.nodup_finRange m)
  let face (p : Subset m) : A.Input := if h : A.face p then ⟨p,h⟩ else A.empty
  refine ⟨xs.flatMap (fun p => xs.map (Cell.mk (face p))),?_⟩
  rintro ⟨p,q⟩
  apply List.mem_flatMap.mpr
  refine ⟨p.val,all _,List.mem_map.mpr ⟨q,all _,?_⟩⟩
  unfold face
  rw [dite_eq_left p.property]

theorem bc (A : Complex m) : BC (Cell A) := by
  rintro P ⟨w,h⟩
  let left : Subset m := ⟨fun i => ∃ x, P x ∧ x.left.val.has i,
    fun _ _ => List.mem_finRange _,by
      obtain ⟨i,b,d⟩ := w.left.val.miss
      exact ⟨i,b,fun ⟨x,p,t⟩ => d ((h x p).1 i t)⟩⟩
  let right : Subset m := ⟨fun i => ∃ x, P x ∧ x.right.has i,
    fun _ _ => List.mem_finRange _,by
      obtain ⟨i,b,d⟩ := w.right.miss
      exact ⟨i,b,fun ⟨x,p,t⟩ => d ((h x p).2 i t)⟩⟩
  have ok : left ≤ w.left.val := fun i ⟨x,p,t⟩ => (h x p).1 i t
  refine ⟨⟨⟨left,A.down ok w.left.property⟩,right⟩,?_,?_⟩
  · exact fun x p => ⟨fun _ t => ⟨x,p,t⟩,fun _ t => ⟨x,p,t⟩⟩
  · exact fun _ b => ⟨fun i ⟨x,p,t⟩ => (b x p).1 i t,fun i ⟨x,p,t⟩ => (b x p).2 i t⟩

def test (A : Complex m) : Tests A (Cell A) where
  rel x := A.Admissible x ∧ ∃ i, ¬ (x i).right.has i
  bounded := by
    rintro x ⟨w,h⟩
    obtain ⟨i,_,d⟩ := w.right.miss
    exact ⟨fun _ => ⟨w,fun j _ => h j⟩,i,fun t => d ((h i).2 i t)⟩
  faces h := h.1
  lower := by
    rintro x y ⟨p,i,d⟩ h
    refine ⟨?_,i,fun t => d ((h i).2 i t)⟩
    intro u
    obtain ⟨w,b⟩ := p u
    exact ⟨w,fun j t => tr (h j) (b j t)⟩

def base (A : Complex m) : Stage A where
  E := Cell A
  pos := inferInstanceAs (Pos (Cell A))
  zero := ⟨A.empty,blank A.two⟩
  least _ := ⟨fun _ h => False.elim h,fun _ h => False.elim h⟩
  tests := test A
  finite := finite A
  bc := bc A

def put (A : Complex m) (v : Subset m) : Cell A := ⟨A.empty,v⟩

def transfer (c : A.Assignment) (x : Cell A) := put A (c.value x.left)

theorem mono (c : A.Assignment) : Mono (transfer c) :=
  fun _ _ h => ⟨rr,c.inc h.1⟩

theorem breaks (c : A.Assignment) : ¬ Keeps (test A) (transfer c) := by
  let x (i : Fin m) : Cell A := ⟨A.point i,blank A.two⟩
  have pass : (test A).rel x := by
    refine ⟨?_,⟨0,by have := A.two; omega⟩,not_false⟩
    intro p
    refine ⟨⟨p,blank A.two⟩,fun i hi => ⟨?_,rr⟩⟩
    intro j h
    exact (show j = i from h).symm ▸ hi
  intro keeps
  obtain ⟨i,d⟩ := (keeps pass).2
  exact d (c.extensive (A.point i) i rfl)

end Cell
end Independent.Family
