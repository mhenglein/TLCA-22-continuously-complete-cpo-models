import FamilyFinite

/-! The tower uses only order and preservation of the tuple test.
We do not require or assume continuity of any choice of representatives. -/
namespace Independent.Family
variable {r : Nat} {K : Complex r}
variable {S T : Stage K}

structure Map (S T : Stage K) where
  run : S.E → T.E
  mono : ∀ ⦃x y⦄, x ≤ y → run x ≤ run y
  rel : ∀ ⦃x⦄, S.tests.rel x → T.tests.rel (fun i => run (x i))

theorem Complex.Admissible.map {A B : Type} [Pos A] [Pos B] {x : Fin r → A}
    (p : K.Admissible x) (f : A → B) (m : ∀ ⦃a b⦄, a ≤ b → f a ≤ f b) :
    K.Admissible (fun i => f (x i)) := by
  intro i
  obtain ⟨w,u⟩ := p i
  exact ⟨f w,fun k ne => m (u k ne)⟩

def conjugate (e : Map S T) (p : Map T S) : Map S.next T.next where
  run f := Arrow.mk (fun x => e.run (Arrow.run f (p.run x)))
    (fun _ _ h => e.mono (Arrow.mono f (p.mono h)))
    (fun _ h => e.rel (Arrow.keeps f (p.rel h)))
  mono := fun _ _ h x => e.mono (h (p.run x))
  rel := by
    intro a h
    let z := fun f : Arrow S => Arrow.mk (fun x => e.run (f.run (p.run x)))
      (fun _ _ h => e.mono (f.mono (p.mono h)))
      (fun _ h => e.rel (f.keeps (p.rel h)))
    exact ⟨Complex.Admissible.map h.1 z (fun _ _ q x => e.mono (q (p.run x))),
      fun _ u => e.rel (h.2 (p.rel u))⟩

structure Link (S T : Stage K) where
  e : Map S T
  p : Map T S
  pe : ∀ x, p.run (e.run x) = x
  ep : ∀ x, e.run (p.run x) ≤ x

def Link.base (S : Stage K) : Link S S.next where
  e := ⟨Arrow.const,fun _ _ h _ => h,by
    intro x h
    exact ⟨Complex.Admissible.map (S.tests.faces h) Arrow.const (fun _ _ p _ => p),fun _ _ => h⟩⟩
  p := ⟨fun f => Arrow.run f S.zero,fun _ _ h => h _,
    fun _ h => h.2 (S.tests.bounded (x := fun _ => S.zero) ⟨S.zero,fun _ => rr⟩)⟩
  pe _ := rfl
  ep f x := Arrow.mono f (S.least x)

def Link.next (l : Link S T) : Link S.next T.next where
  e := conjugate l.e l.p
  p := conjugate l.p l.e
  pe := by
    intro f
    apply Arrow.ext
    intro x
    change l.p.run (l.e.run (Arrow.run f (l.p.run (l.e.run x)))) = Arrow.run f x
    rw [l.pe,l.pe]
  ep g x := tr (l.ep _) (Arrow.mono g (l.ep x))

def stage (G : Stage K) : Nat → Stage K
  | 0 => G
  | n+1 => (stage G n).next

abbrev El (G : Stage K) (n : Nat) := (stage G n).E

def link (G : Stage K) : (n : Nat) → Link (stage G n) (stage G (n+1))
  | 0 => Link.base G
  | n+1 => (link G n).next

variable (G : Stage K)
abbrev up (n : Nat) := (link G n).e.run
abbrev dn (n : Nat) := (link G n).p.run
abbrev act (n : Nat) (a : El G (n+1)) (x : El G n) := Arrow.run (S := stage G n) a x

theorem cancel (n : Nat) (x : El G n) : dn G n (up G n x) = x := (link G n).pe x
theorem cut (n : Nat) (x : El G (n+1)) : up G n (dn G n x) ≤ x := (link G n).ep x

theorem down_app (n : Nat) (a : El G (n+2)) (x : El G n) :
    act G n (dn G (n+1) a) x = dn G n (act G (n+1) a (up G n x)) := rfl

theorem up_app (n : Nat) (a : El G (n+1)) (x : El G (n+1)) :
    act G (n+1) (up G (n+1) a) x = up G n (act G n a (dn G n x)) := rfl

end Independent.Family
