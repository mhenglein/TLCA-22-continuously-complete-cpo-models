import SevenFinite

/-! The tower uses only order, the three tests and a unary predicate.
We do not require or assume continuity of any choice of representatives. -/
namespace Independent.Seven
variable {S T : Stage}

structure Map (S T : Stage) where
  run : S.E → T.E
  mono : ∀ ⦃x y⦄, x ≤ y → run x ≤ run y
  rel : ∀ ⦃j x y z⦄, S.tests.rel j x y z → T.tests.rel j (run x) (run y) (run z)

theorem Map.pair (f : Map S T) {x y} (h : Pair x y) : Pair (f.run x) (f.run y) := by
  obtain ⟨w,a,b⟩ := h
  exact ⟨f.run w,f.mono a,f.mono b⟩

def conjugate (e : Map S T) (p : Map T S) : Map S.next T.next where
  run f := Arrow.mk (fun x => e.run (Arrow.run f (p.run x)))
    (fun _ _ h => e.mono (Arrow.mono f (p.mono h)))
    (fun _ _ _ _ h => e.rel (Arrow.keeps f (p.rel h)))
  mono := fun _ _ h x => e.mono (h (p.run x))
  rel := by
    intro j a b c h
    let r := fun f : Arrow S => Arrow.mk (fun x => e.run (f.run (p.run x)))
      (fun _ _ h => e.mono (f.mono (p.mono h)))
      (fun _ _ _ _ h => e.rel (f.keeps (p.rel h)))
    have pair {x y : Arrow S} : Pair x y → Pair (r x) (r y) := by
      rintro ⟨w,u,v⟩
      exact ⟨r w,fun z => e.mono (u (p.run z)),fun z => e.mono (v (p.run z))⟩
    exact ⟨⟨pair h.1.1,pair h.1.2.1,pair h.1.2.2⟩,
      fun _ _ _ u => e.rel (h.2 (p.rel u))⟩

structure Link (S T : Stage) where
  e : Map S T
  p : Map T S
  pe : ∀ x, p.run (e.run x) = x
  ep : ∀ x, e.run (p.run x) ≤ x

def Link.base (S : Stage) : Link S S.next where
  e := ⟨Arrow.const,fun _ _ h _ => h,by
    intro j x y z h
    have aux {a b : S.E} (v : Pair a b) : Pair (Arrow.const a) (Arrow.const b) := by
      obtain ⟨w,i,k⟩ := v
      exact ⟨Arrow.const w,fun _ => i,fun _ => k⟩
    have u := S.tests.pairs h
    exact ⟨⟨aux u.1,aux u.2.1,aux u.2.2⟩,fun _ _ _ _ => h⟩⟩
  p := ⟨fun f => Arrow.run f S.zero,fun _ _ h => h _,
    fun _ _ _ _ h => h.2 (S.tests.bounded _ ⟨_,rr,rr,rr⟩)⟩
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

def stage (G : Stage) : Nat → Stage
  | 0 => G
  | n+1 => (stage G n).next

abbrev El (G : Stage) (n : Nat) := (stage G n).E

def link (G : Stage) : (n : Nat) → Link (stage G n) (stage G (n+1))
  | 0 => Link.base G
  | n+1 => (link G n).next

variable (G : Stage)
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

end Independent.Seven
