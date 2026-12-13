import SevenProfile

/-! Recover all eleven points from the chain of allowed transitions.
Every nonzero point can be exchanged with an incomparable point by a
small-range monotone ground map. -/
namespace Independent.Seven.Ground
attribute [local simp] le_order
open FiniteRange

private theorem hasAtom {x : E} (h : x ≠ zero) : ∃ i, atom i ≤ x := by
  cases x
  · exact (h rfl).elim
  · exact ⟨.A,rr⟩
  · exact ⟨.B,rr⟩
  · exact ⟨.C,rr⟩
  · exact ⟨.D,rr⟩
  · exact ⟨.A,atom_le_pair .A .B⟩
  · exact ⟨.A,atom_le_pair .A .C⟩
  · exact ⟨.A,atom_le_pair .A .D⟩
  · exact ⟨.B,atom_le_pair .B .C⟩
  · exact ⟨.B,atom_le_pair .B .D⟩
  · exact ⟨.C,atom_le_pair .C .D⟩

theorem byAtoms {x y : E} (h : ∀ i, atom i ≤ x → atom i ≤ y) : x ≤ y := by
  have p := h .A
  have q := h .B
  have r := h .C
  have s := h .D
  cases x <;> cases y <;> simp [atom,order] at p q r s ⊢

theorem fixed (u : E → E) (sur : ∀ y, ∃ x, u x = y)
    (ord : ∀ x y, u x ≤ u y ↔ x ≤ y)
    (moves : ∀ f, Mono f → Keeps groundTests f →
      ∃ g, Mono g ∧ Keeps groundTests g ∧ ∀ x, g (u x) = u (f x)) :
    ∀ x, u x = x := by
  have inj : Function.Injective u := by
    intro x y h
    exact Pos.anti ((ord x y).mp (by rw [h]; exact rr)) ((ord y x).mp (by rw [h]; exact rr))
  have z : u zero = zero := by
    obtain ⟨x,h⟩ := sur zero
    exact Pos.anti (tr ((ord _ _).mpr (least x)) (by rw [h]; exact rr)) (least _)
  have atoms (i) : ∃ k, u (atom i) = atom k := by
    have h : u (atom i) ≠ zero := fun e => atom_ne_zero i (inj (e.trans z.symm))
    obtain ⟨k,m⟩ := hasAtom h
    obtain ⟨x,t⟩ := sur (atom k)
    have l := (ord _ _).mp (tr (show u x ≤ atom k by rw [t]; exact rr) m)
    rcases below_atom l with rfl | rfl
    · exact (atom_ne_zero k (t.symm.trans z)).elim
    exact ⟨k,t⟩
  obtain ⟨i,u₁⟩ := atoms .A
  obtain ⟨j,u₂⟩ := atoms .B
  obtain ⟨k,u₃⟩ := atoms .C
  obtain ⟨l,u₄⟩ := atoms .D
  have dif {x y p q : Label} (s : u (atom x) = atom p) (t : u (atom y) = atom q)
      (xy : x ≠ y) : p ≠ q := by
    intro h
    rw [h] at s
    exact xy (atom_inj (inj (s.trans t.symm)))
  have d : Four i j k l := ⟨dif u₁ u₂ (by decide),dif u₁ u₃ (by decide),
    dif u₁ u₄ (by decide),dif u₂ u₃ (by decide),dif u₂ u₄ (by decide),
    dif u₃ u₄ (by decide)⟩
  have send {f : E → E} (m : Mono f) (w : Keeps groundTests f)
      (p q r n) (h : groundTests.rel n (u p) (u q) (u r)) :
      groundTests.rel n (u (f p)) (u (f q)) (u (f r)) := by
    obtain ⟨g,_,v,t⟩ := moves f m w
    rw [← t,← t,← t]
    exact v h
  have eq : i = .A ∧ j = .B ∧ k = .C ∧ l = .D := by
    apply fourFixed d
    · rw [← u₁,← u₂,← u₃,← u₄]
      exact send firstMono firstKeep .b .c .d
    · rw [← u₁,← u₂,← u₃,← u₄]
      exact send secondMono secondKeep .a .c .d
    · rw [← u₁,← u₂,← u₃,← u₄]
      exact send thirdMono thirdKeep .a .b .d
  rcases eq with ⟨rfl,rfl,rfl,rfl⟩
  have mark (p) : u (atom p) = atom p := by
    cases p
    · exact u₁
    · exact u₂
    · exact u₃
    · exact u₄
  intro x
  have rel (p) : atom p ≤ u x ↔ atom p ≤ x := by
    have h := ord (atom p) x
    rwa [mark] at h
  exact Pos.anti (byAtoms fun p => (rel p).mp) (byAtoms fun p => (rel p).mpr)

private theorem outside {x : E} (h : x ≠ zero) : ∃ y, ¬ x ≤ y ∧ ¬ y ≤ x := by
  cases x
  · exact (h rfl).elim
  · exact ⟨.b,by simp [order]⟩
  · exact ⟨.a,by simp [order]⟩
  · exact ⟨.a,by simp [order]⟩
  · exact ⟨.a,by simp [order]⟩
  · exact ⟨.c,by simp [order]⟩
  · exact ⟨.b,by simp [order]⟩
  · exact ⟨.b,by simp [order]⟩
  · exact ⟨.a,by simp [order]⟩
  · exact ⟨.a,by simp [order]⟩
  · exact ⟨.a,by simp [order]⟩

theorem exchange (x : E) (h : x ≠ zero) :
    ∃ y f, y ≠ x ∧ Mono f ∧ Keeps groundTests f ∧ f x = y ∧ f y = x := by
  classical
  obtain ⟨y,p,q⟩ := outside h
  have top : ∃ w, Pair x y → x ≤ w ∧ y ≤ w := by
    by_cases bnd : Pair x y
    · obtain ⟨w,u,v⟩ := bnd
      exact ⟨w,fun _ => ⟨u,v⟩⟩
    exact ⟨zero,fun z => (bnd z).elim⟩
  obtain ⟨w,t⟩ := top
  let f := fun z => if x ≤ z then if y ≤ z then w else y else if y ≤ z then x else zero
  have m : Mono f := by
    intro s z sz
    unfold f
    by_cases xz : x ≤ z
    · rw [ite_eq_left xz]
      by_cases yz : y ≤ z
      · rw [ite_eq_left yz]
        obtain ⟨l,r⟩ := t ⟨z,xz,yz⟩
        split <;> split <;> first | exact l | exact r | exact rr | exact least _
      have ys : ¬ y ≤ s := fun u => yz (tr u sz)
      rw [ite_eq_right yz,ite_eq_right ys,ite_eq_right ys]
      split
      · exact rr
      exact least _
    have xs : ¬ x ≤ s := fun u => xz (tr u sz)
    rw [ite_eq_right xz,ite_eq_right xs]
    by_cases ys : y ≤ s
    · rw [ite_eq_left ys,ite_eq_left (tr ys sz)]; exact rr
    rw [ite_eq_right ys]; exact least _
  have size : AtMost 6 f := by
    refine ⟨[zero,x,y,w],by change 4 ≤ 6; decide,fun z => ?_⟩
    unfold f
    split <;> split <;> simp
  refine ⟨y,f,fun e => q (e.symm ▸ (rr : x ≤ x)),m,keepsSix m zero least _ size,?_,?_⟩
  · unfold f; rw [ite_eq_left rr,ite_eq_right q]
  unfold f; rw [ite_eq_right p,ite_eq_left rr]

end Independent.Seven.Ground
