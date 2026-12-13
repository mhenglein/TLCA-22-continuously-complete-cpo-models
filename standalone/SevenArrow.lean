import SevenStage

/-! The function stage needs three-coherence of the relations, not just
of the underlying order. Bounds on pairs must themselves be arrows. -/
namespace Independent.Seven
open WitnessCube FiniteRange

variable {I D : Type} [Pos D]

theorem boundedJoin (bc : BC D) (a : I → D) (h : Bounded a) : ∃ x, Lim a x := by
  obtain ⟨t,u⟩ := h
  obtain ⟨x,v⟩ := bc (Occurs a) ⟨t,by rintro _ ⟨i,rfl⟩; exact u i⟩
  refine ⟨x,fun i => v.up _ ⟨i,rfl⟩,fun y hy => v.least _ ?_⟩
  rintro _ ⟨i,rfl⟩
  exact hy i

def Local (a : I → D) := ∀ i k l, Triple (a i) (a k) (a l)

theorem localBound (S : Stage) (a : I → S.E) (q : Local a) : Bounded a := by
  have o := S.strong 0 I a a a (fun i k l => by
    obtain ⟨t,h⟩ := q i k l
    exact ⟨t,t,t,S.tests.bounded _ ⟨t,rr,rr,rr⟩,h,h,h⟩)
  obtain ⟨x,_,_,_,h,_⟩ := o
  exact ⟨x,h⟩

theorem together {a b : I → D} {x y : D} (s : Lim a x) (t : Lim b y)
    (u : ∀ j k l, ∃ p q, Pair p q ∧ Within (a j) (a k) (a l) p ∧
      Within (b j) (b k) (b l) q)
    (co : ∀ (J : Type) (v : J → D), Local v → Bounded v) : Pair x y := by
  let v (z : I × Bool) := if z.2 then a z.1 else b z.1
  have h : Local v := by
    rintro ⟨j,i⟩ ⟨k,m⟩ ⟨l,n⟩
    obtain ⟨p,q,⟨r,pr,qr⟩,⟨ap,bp,cp⟩,⟨aq,bq,cq⟩⟩ := u j k l
    refine ⟨r,?_,?_,?_⟩
    · cases i; exact tr aq qr; exact tr ap pr
    · cases m; exact tr bq qr; exact tr bp pr
    · cases n; exact tr cq qr; exact tr cp pr
  obtain ⟨w,hw⟩ := co _ v h
  exact ⟨w,s.least _ (fun i => hw (i,true)),t.least _ (fun i => hw (i,false))⟩

structure Arrow (S : Stage) where
  run : S.E → S.E
  mono : Mono run
  keeps : Keeps S.tests run

namespace Arrow
variable {S : Stage}

theorem ext {a b : Arrow S} (h : ∀ x, a.run x = b.run x) : a = b := by
  cases a; cases b
  congr 1; exact funext h

instance : Pos (Arrow S) where
  le f g := ∀ x, f.run x ≤ g.run x
  refl _ _ := rr
  trans h k x := tr (h x) (k x)
  anti h k := ext fun x => Pos.anti (h x) (k x)

def const (x : S.E) : Arrow S :=
  ⟨fun _ => x, fun _ _ _ => rr, fun j _ _ _ _ => S.tests.bounded j ⟨x,rr,rr,rr⟩⟩

def tests (S : Stage) : Tests (Arrow S) where
  rel j a b c := (Pair a b ∧ Pair a c ∧ Pair b c) ∧
    ∀ ⦃x y z⦄, S.tests.rel j x y z → S.tests.rel j (a.run x) (b.run y) (c.run z)
  bounded := by
    rintro j a b c ⟨w,p,q,r⟩
    exact ⟨⟨⟨w,p,q⟩,⟨w,p,r⟩,⟨w,q,r⟩⟩,fun x y z h =>
      S.tests.lower (w.keeps h) (p x) (q y) (r z)⟩
  pairs h := h.1
  lower := by
    rintro j a b c f g h ⟨⟨⟨u,s,t⟩,⟨v,p,q⟩,⟨w,m,n⟩⟩,e⟩ i k l
    exact ⟨⟨⟨u,tr i s,tr k t⟩,⟨v,tr i p,tr l q⟩,⟨w,tr k m,tr l n⟩⟩,
      fun x y z r => S.tests.lower (e r) (i x) (k y) (l z)⟩

theorem join (a : I → Arrow S) (h : Local a) :
    ∃ f, Lim a f ∧ ∀ x, Lim (fun i => (a i).run x) (f.run x) := by
  have pt (x : S.E) := boundedJoin S.bc (fun i => (a i).run x)
    (localBound S _ (fun i k l => by
      obtain ⟨g,p,q,r⟩ := h i k l
      exact ⟨g.run x,p x,q x,r x⟩))
  let v := fun x => (pt x).choose
  have L (x) : Lim (fun i => (a i).run x) (v x) := (pt x).choose_spec
  have m : Mono v := fun _ _ e => (L _).least _ fun i => tr ((a i).mono e) ((L _).up i)
  have t : Keeps S.tests v := by
    intro j x y z rel
    obtain ⟨p,q,r,u,hx,hy,hz⟩ := S.strong j I
      (fun i => (a i).run x) (fun i => (a i).run y) (fun i => (a i).run z)
      (fun i k l => by
        obtain ⟨g,s,b,c⟩ := h i k l
        exact ⟨_,_,_,g.keeps rel,⟨s x,b x,c x⟩,⟨s y,b y,c y⟩,⟨s z,b z,c z⟩⟩)
    exact S.tests.lower u ((L x).least _ hx) ((L y).least _ hy) ((L z).least _ hz)
  exact ⟨⟨v,m,t⟩,⟨fun i x => (L x).up i,fun _ u x => (L x).least _ fun i => u i x⟩,L⟩

theorem bc (S : Stage) : BC (Arrow S) := by
  rintro P ⟨w,h⟩
  obtain ⟨f,u,_⟩ := join (fun x : Subtype P => x.val)
    (fun i k l => ⟨w,h _ i.property,h _ k.property,h _ l.property⟩)
  exact ⟨f,fun x p => u.up ⟨x,p⟩,fun y v => u.least _ (fun i => v _ i.property)⟩

theorem strong (S : Stage) : Strong (tests S) := by
  intro j J a b c h
  have co : ∀ (K : Type) (v : K → Arrow S), Local v → Bounded v := by
    intro K v u
    obtain ⟨g,t,_⟩ := join v u
    exact ⟨g,t.up⟩
  obtain ⟨f,fa,fv⟩ := join a (fun i k l => by
    obtain ⟨p,_,_,_,u,_⟩ := h i k l; exact ⟨p,u⟩)
  obtain ⟨g,gb,gv⟩ := join b (fun i k l => by
    obtain ⟨_,q,_,_,_,u,_⟩ := h i k l; exact ⟨q,u⟩)
  obtain ⟨d,dc,dv⟩ := join c (fun i k l => by
    obtain ⟨_,_,r,_,_,_,u⟩ := h i k l; exact ⟨r,u⟩)
  refine ⟨f,g,d,⟨⟨together fa gb ?_ co,together fa dc ?_ co,together gb dc ?_ co⟩,?_⟩,
    fa.up,gb.up,dc.up⟩
  · intro i k l
    obtain ⟨p,q,_,s,u,v,_⟩ := h i k l
    exact ⟨p,q,s.1.1,u,v⟩
  · intro i k l
    obtain ⟨p,_,r,s,u,_,w⟩ := h i k l
    exact ⟨p,r,s.1.2.1,u,w⟩
  · intro i k l
    obtain ⟨_,q,r,s,_,v,w⟩ := h i k l
    exact ⟨q,r,s.1.2.2,v,w⟩
  intro x y z rel
  obtain ⟨p,q,r,u,hx,hy,hz⟩ := S.strong j J
    (fun i => (a i).run x) (fun i => (b i).run y) (fun i => (c i).run z)
    (fun i k l => by
      obtain ⟨p,q,r,s,⟨m,n,o⟩,⟨e,t,v⟩,⟨b₁,b₂,b₃⟩⟩ := h i k l
      exact ⟨_,_,_,s.2 rel,⟨m x,n x,o x⟩,⟨e y,t y,v y⟩,⟨b₁ z,b₂ z,b₃ z⟩⟩)
  exact S.tests.lower u ((fv x).least _ hx) ((gv y).least _ hy) ((dv z).least _ hz)

end Arrow
end Independent.Seven
