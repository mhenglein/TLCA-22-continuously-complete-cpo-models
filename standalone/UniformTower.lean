import UniformFinite

/-! The tower uses only order, the tests and a unary predicate.
We do not require or assume continuity of any choice of representatives. -/
namespace Independent.Uniform
variable {r : Nat}
variable {S T : Stage r}

structure Map (S T : Stage r) where
  run : S.E → T.E
  mono : ∀ ⦃x y⦄, x ≤ y → run x ≤ run y
  rel : ∀ ⦃j x⦄, S.tests.rel j x → T.tests.rel j (fun i => run (x i))

theorem Proper.map {A B : Type} [Pos A] [Pos B] {x : Fin r → A}
    (p : Proper x) (f : A → B) (m : ∀ ⦃a b⦄, a ≤ b → f a ≤ f b) :
    Proper (fun i => f (x i)) := by
  intro i
  obtain ⟨w,u⟩ := p i
  exact ⟨f w,fun k ne => m (u k ne)⟩

def conjugate (e : Map S T) (p : Map T S) : Map S.next T.next where
  run f := Arrow.mk (fun x => e.run (Arrow.run f (p.run x)))
    (fun _ _ h => e.mono (Arrow.mono f (p.mono h)))
    (fun _ _ h => e.rel (Arrow.keeps f (p.rel h)))
  mono := fun _ _ h x => e.mono (h (p.run x))
  rel := by
    intro j a h
    let z := fun f : Arrow S => Arrow.mk (fun x => e.run (f.run (p.run x)))
      (fun _ _ h => e.mono (f.mono (p.mono h)))
      (fun _ _ h => e.rel (f.keeps (p.rel h)))
    exact ⟨Proper.map h.1 z (fun _ _ q x => e.mono (q (p.run x))),
      fun _ u => e.rel (h.2 (p.rel u))⟩

structure Link (S T : Stage r) where
  e : Map S T
  p : Map T S
  pe : ∀ x, p.run (e.run x) = x
  ep : ∀ x, e.run (p.run x) ≤ x

def Link.base (S : Stage r) : Link S S.next where
  e := ⟨Arrow.const,fun _ _ h _ => h,by
    intro j x h
    exact ⟨Proper.map (S.tests.proper h) Arrow.const (fun _ _ p _ => p),fun _ _ => h⟩⟩
  p := ⟨fun f => Arrow.run f S.zero,fun _ _ h => h _,
    fun _ _ h => h.2 (S.tests.bounded _ (x := fun _ => S.zero) ⟨S.zero,fun _ => rr⟩)⟩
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

def stage (G : Stage r) : Nat → Stage r
  | 0 => G
  | n+1 => (stage G n).next

abbrev El (G : Stage r) (n : Nat) := (stage G n).E

def link (G : Stage r) : (n : Nat) → Link (stage G n) (stage G (n+1))
  | 0 => Link.base G
  | n+1 => (link G n).next

variable (G : Stage r)
abbrev up (n : Nat) := (link G n).e.run
abbrev dn (n : Nat) := (link G n).p.run
abbrev act (n : Nat) (a : El G (n+1)) (x : El G n) := Arrow.run (S := stage G n) a x

theorem cancel (n : Nat) (x : El G n) : dn G n (up G n x) = x := (link G n).pe x
theorem cut (n : Nat) (x : El G (n+1)) : up G n (dn G n x) ≤ x := (link G n).ep x

theorem down_app (n : Nat) (a : El G (n+2)) (x : El G n) :
    act G n (dn G (n+1) a) x = dn G n (act G (n+1) a (up G n x)) := rfl

theorem up_app (n : Nat) (a : El G (n+1)) (x : El G (n+1)) :
    act G (n+1) (up G (n+1) a) x = up G n (act G n a (dn G n x)) := rfl

def Z : (n : Nat) → El G n → Prop
  | 0, x => x = G.zero
  | n+1, f => ∀ x, Z n x → Z n (act G n f x)

theorem moveZ (n : Nat) :
    (∀ x, Z G n x → Z G (n+1) (up G n x)) ∧
    (∀ f, Z G (n+1) f → Z G n (dn G n f)) := by
  induction n with
  | zero =>
    exact ⟨fun _ h _ _ => h,fun _ h => h G.zero rfl⟩
  | succ n ih =>
    exact ⟨fun _ h _ a => ih.1 _ (h _ (ih.2 _ a)),fun _ h _ a => ih.2 _ (h _ (ih.1 _ a))⟩

end Independent.Uniform
