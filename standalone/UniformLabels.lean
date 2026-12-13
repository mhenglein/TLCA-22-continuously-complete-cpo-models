import UniformMoves

/-! Recover the label order without naming any tests in the automorphism
hypothesis. Surjectivity on the target face already detects the order. -/
namespace Independent.Uniform.Ground
open FiniteRange
variable {r : Nat} {h : 2 ≤ r}

def Reaches (h : 2 ≤ r) (a b : Label r) :=
  ∃ f : E r → E r, Mono f ∧ Pres h f ∧
    ∀ d, d ≠ b → ∃ c, c ≠ a ∧ f (atom h c) = atom h d

theorem reachesOrder {a b : Label r} (m : Reaches h a b) : b.val ≤ a.val := by
  apply Nat.le_of_not_gt
  intro lt
  have bl := b.isLt
  let j : Fin r := ⟨a.val,by omega⟩
  let t := fun i => atom h (layout a i)
  have rel : Rel h j t := .inr ⟨a,_,Nat.le_refl _,frame a,fun _ => rfl⟩
  obtain ⟨f,_,p,v⟩ := m
  have hit (d) (ne : d ≠ b) : ∃ i, f (t i) = atom h d := by
    obtain ⟨c,ca,e⟩ := v d ne
    obtain ⟨i,rfl⟩ := (frame a).onto c ca
    exact ⟨i,e⟩
  rcases p rel with ⟨z,w⟩|⟨c,u,l,g,e⟩
  · obtain ⟨c,d,ne,nc,nd⟩ := z.miss
    have only (k) (n : ¬ z.has k) : k = b := by
      apply Classical.byContradiction
      intro q
      obtain ⟨i,eq⟩ := hit k q
      exact n ((atom_le h k z).mp (eq ▸ w i))
    exact ne ((only c nc).trans (only d nd).symm)
  have cb : c ≠ b := fun eq => Nat.not_le_of_lt lt (eq ▸ l)
  obtain ⟨i,q⟩ := hit c cb
  exact g.avoid i (atom_inj ((e i).symm.trans q))

theorem reachIff (h : 2 ≤ r) (a b : Label r) :
    Reaches h a b ↔ b.val ≤ a.val := by
  refine ⟨reachesOrder,fun le => ?_⟩
  by_cases ne : a = b
  · subst b
    exact ⟨id,fun _ _ t => t,fun _ _ t => t,fun d n => ⟨d,n,rfl⟩⟩
  refine ⟨move a b,move_mono a b,move_pres h ne le,?_⟩
  intro d n
  have q : swapLabel a b d ≠ a := fun e => n ((swap_eq_a_iff ne).mp e)
  exact ⟨_,q,by rw [move_atom_of_ne_a h ne q,swap_involutive ne]⟩

private theorem orderedFix (p : Label r → Label r)
    (onto : ∀ i, ∃ j, p j = i) (inj : ∀ ⦃i k⦄, p i = p k → i = k)
    (mono : ∀ ⦃a b⦄, a.val ≤ b.val → (p a).val ≤ (p b).val) :
    ∀ i, p i = i := by
  have fix (n : Nat) : ∀ i, i.val = n → p i = i := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i ei
      by_cases smaller : (p i).val < i.val
      · exact inj (ih (p i).val (ei ▸ smaller) (p i) rfl)
      obtain ⟨k,eq⟩ := onto i
      by_cases lt : k.val < i.val
      · have t := ih k.val (ei ▸ lt) k rfl
        exact (Nat.ne_of_lt lt (congrArg Fin.val (t.symm.trans eq))).elim
      have le := mono (Nat.le_of_not_gt lt)
      rw [eq] at le
      exact Fin.ext (Nat.le_antisymm le (Nat.le_of_not_gt smaller))
  exact fun i => fix i.val i rfl

private theorem hasLabel (x : E r) (nz : x ≠ zero h) : ∃ a, x.has a :=
  Classical.byContradiction fun n =>
    nz (ext fun a => ⟨fun t => (n ⟨a,t⟩).elim,fun t => False.elim t⟩)

theorem rigid (h : 2 ≤ r)
    (u : E r → E r) (onto : ∀ y, ∃ x, u x = y)
    (ord : ∀ x y, u x ≤ u y ↔ x ≤ y)
    (conj : ∀ f : E r → E r, Mono f → Pres h f →
      ∃ g : E r → E r, Mono g ∧ Pres h g ∧ ∀ x, g (u x) = u (f x)) :
    ∀ x, u x = x := by
  have inj {x y} (e : u x = u y) : x = y :=
    Pos.anti ((ord x y).mp (e ▸ rr)) ((ord y x).mp (e ▸ rr))
  have bot : u (zero h) = zero h := by
    obtain ⟨x,e⟩ := onto (zero h)
    have l := (ord (zero h) x).mpr (least h _)
    rw [e] at l
    exact Pos.anti l (least h _)
  have nonzero (b) : atom h b ≠ zero h := fun e =>
    absurd ((atom_le h b _).mp (show atom h b ≤ zero h by rw [e]; exact rr)) not_false
  have atoms (a) : ∃ b, u (atom h a) = atom h b := by
    have nz : u (atom h a) ≠ zero h := fun e =>
      nonzero a (inj (e.trans bot.symm))
    obtain ⟨b,hb⟩ := hasLabel _ nz
    obtain ⟨x,t⟩ := onto (atom h b)
    have l : x ≤ atom h a := (ord _ _).mp (by rw [t]; exact (atom_le _ _ _).mpr hb)
    have xn : x ≠ zero h := fun e => nonzero b (t.symm.trans ((congrArg u e).trans bot))
    obtain ⟨c,v⟩ := hasLabel _ xn
    have ca : c = a := l _ v
    subst c
    exact ⟨b,by rw [← t,Pos.anti l ((atom_le _ _ _).mpr v)]⟩
  let p := fun a => (atoms a).choose
  have atp (a) : u (atom h a) = atom h (p a) := (atoms a).choose_spec
  have pi : ∀ ⦃a b⦄, p a = p b → a = b := by
    intro a b e
    exact atom_inj (inj (by rw [atp,atp,e]))
  have ps (b) : ∃ a, p a = b := by
    obtain ⟨x,t⟩ := onto (atom h b)
    have nz : x ≠ zero h := fun e => nonzero b (t.symm.trans ((congrArg u e).trans bot))
    obtain ⟨a,q⟩ := hasLabel _ nz
    have l := (ord _ _).mpr ((atom_le h a _).mpr q)
    rw [t,atp] at l
    exact ⟨a,l _ rfl⟩
  have pm : ∀ ⦃b a⦄, b.val ≤ a.val → (p b).val ≤ (p a).val := by
    intro b a le
    rcases Nat.eq_or_lt_of_le le with e|lt
    · rw [Fin.ext e]; exact Nat.le_refl _
    obtain ⟨f,m,k,w⟩ := (reachIff h a b).mpr (Nat.le_of_lt lt)
    obtain ⟨g,gm,gk,t⟩ := conj f m k
    apply reachesOrder (h := h)
    refine ⟨g,gm,gk,fun d ne => ?_⟩
    obtain ⟨s,rfl⟩ := ps d
    obtain ⟨c,ca,l⟩ := w s (fun e => ne (congrArg p e))
    exact ⟨p c,fun e => ca (pi e),by rw [← atp,t,l,atp]⟩
  have fix := orderedFix p ps pi pm
  intro x
  apply ext
  intro a
  have q := ord (atom h a) x
  rw [atp,fix,atom_le,atom_le] at q
  exact q

end Independent.Uniform.Ground
