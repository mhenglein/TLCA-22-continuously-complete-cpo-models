import UniformStage

/-! Every family with bounds on its r-element selections has a pointwise
join in the arrow stage. Related upper tuples are treated column by column. -/
namespace Independent.Uniform
open WitnessCube FiniteRange
variable {r : Nat} {I D : Type} [Pos D]

theorem boundedJoin (bc : BC D) (a : I → D) (h : Bounded a) : ∃ x, Lim a x := by
  obtain ⟨t,u⟩ := h
  obtain ⟨x,v⟩ := bc (Occurs a) ⟨t,by rintro _ ⟨i,rfl⟩; exact u i⟩
  refine ⟨x,fun i => v.up _ ⟨i,rfl⟩,fun y hy => v.least _ ?_⟩
  rintro _ ⟨i,rfl⟩
  exact hy i

def Local (r : Nat) (a : I → D) :=
  ∀ f : Fin r → I, ∃ t, ∀ i, a (f i) ≤ t

theorem localBound (S : Stage r) (a : I → S.E) (q : Local r a) : Bounded a := by
  let j : Fin r := ⟨0,Nat.lt_of_lt_of_le (by decide : 0 < 2) S.two⟩
  obtain ⟨u,_,h⟩ := S.strong j I (fun i _ => a i) (fun f => by
    obtain ⟨t,b⟩ := q f
    exact ⟨fun _ => t,S.tests.bounded _ ⟨t,fun _ => rr⟩,fun k _ => b k⟩)
  exact ⟨u j,fun k => h k j⟩

structure Arrow (S : Stage r) where
  run : S.E → S.E
  mono : Mono run
  keeps : Keeps S.tests run

namespace Arrow
variable {S : Stage r}

theorem ext {a b : Arrow S} (h : ∀ x, a.run x = b.run x) : a = b := by
  cases a; cases b
  congr 1; exact funext h

instance : Pos (Arrow S) where
  le f g := ∀ x, f.run x ≤ g.run x
  refl _ _ := rr
  trans h k x := tr (h x) (k x)
  anti h k := ext fun x => Pos.anti (h x) (k x)

def const (x : S.E) : Arrow S :=
  ⟨fun _ => x, fun _ _ _ => rr, fun j _ _ => S.tests.bounded j ⟨x,fun _ => rr⟩⟩

def tests (S : Stage r) : Tests r (Arrow S) where
  rel j a := Proper a ∧ ∀ ⦃x⦄, S.tests.rel j x → S.tests.rel j (fun i => (a i).run (x i))
  bounded := by
    rintro j a ⟨w,p⟩
    exact ⟨fun _ => ⟨w, fun i _ => p i⟩,fun x h =>
      S.tests.lower (w.keeps h) (fun i => p i (x i))⟩
  proper h := h.1
  lower := by
    rintro j a b ⟨p,e⟩ l
    refine ⟨?_,fun x h => S.tests.lower (e h) (fun i => l i (x i))⟩
    intro i
    obtain ⟨t,u⟩ := p i
    exact ⟨t,fun k ne => tr (l k) (u k ne)⟩

theorem join (a : I → Arrow S) (h : Local r a) :
    ∃ f, Lim a f ∧ ∀ x, Lim (fun i => (a i).run x) (f.run x) := by
  have pt (x : S.E) := boundedJoin S.bc (fun i => (a i).run x)
    (localBound S _ (fun f => by
      obtain ⟨g,p⟩ := h f
      exact ⟨g.run x,fun i => p i x⟩))
  let v := fun x => (pt x).choose
  have L (x) : Lim (fun i => (a i).run x) (v x) := (pt x).choose_spec
  have m : Mono v := fun _ _ e => (L _).least _ fun i => tr ((a i).mono e) ((L _).up i)
  have t : Keeps S.tests v := by
    intro j x rel
    obtain ⟨u,q,hx⟩ := S.strong j I (fun i k => (a i).run (x k)) (fun f => by
      obtain ⟨g,p⟩ := h f
      exact ⟨_,g.keeps rel,fun i k => p i (x k)⟩)
    exact S.tests.lower q (fun k => (L (x k)).least _ (fun i => hx i k))
  exact ⟨⟨v,m,t⟩,⟨fun i x => (L x).up i,fun _ u x => (L x).least _ fun i => u i x⟩,L⟩

theorem bc (S : Stage r) : BC (Arrow S) := by
  rintro P ⟨w,h⟩
  obtain ⟨f,u,_⟩ := join (fun x : Subtype P => x.val)
    (fun a => ⟨w,fun i => h _ (a i).property⟩)
  exact ⟨f,fun x p => u.up ⟨x,p⟩,fun y v => u.least _ (fun i => v _ i.property)⟩

theorem strong (S : Stage r) : Strong (tests S) := by
  intro j J a h
  have col (i : Fin r) := join (fun k => a k i) (fun f => by
    obtain ⟨u,_,p⟩ := h f
    exact ⟨u i,fun k => p k i⟩)
  let b := fun i => (col i).choose
  have lim (i) : Lim (fun k => a k i) (b i) := (col i).choose_spec.1
  refine ⟨b,⟨?_,?_⟩,fun k i => (lim i).up k⟩
  · intro i
    let z := fun t : J × {k : Fin r // k ≠ i} => a t.1 t.2.val
    obtain ⟨w,v,_⟩ := join z (fun f => by
      obtain ⟨u,rel,p⟩ := h (fun k => (f k).1)
      obtain ⟨y,q⟩ := rel.1 i
      exact ⟨y,fun k => tr (p k _) (q _ (f k).2.property)⟩)
    exact ⟨w,fun k ne => (lim k).least w (fun l => v.up (l,⟨k,ne⟩))⟩
  · intro x rel
    obtain ⟨u,q,p⟩ := S.strong j J (fun k i => (a k i).run (x i)) (fun f => by
      obtain ⟨v,t,w⟩ := h f
      exact ⟨_,t.2 rel,fun k i => w k i (x i)⟩)
    exact S.tests.lower q (fun i => ((col i).choose_spec.2 (x i)).least _ (fun k => p k i))

end Arrow
end Independent.Uniform
