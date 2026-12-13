import UniformGround

/-! Exchanging incomparable ground points. If both principal upper sets
are met on an exceptional tuple, each is met in a unique position.
Exchanging just those positions witnesses preservation even at arity two. -/
namespace Independent.Uniform.Ground
open FiniteRange
variable {r : Nat} {x y : E r}

def exchangeMap (x y t : E r) : E r where
  has a := (x ≤ t ∧ y.has a) ∨ (y ≤ t ∧ x.has a)
  miss := by
    by_cases p : x ≤ t
    · by_cases q : y ≤ t
      · obtain ⟨a,b,n,u,v⟩ := t.miss
        exact ⟨a,b,n,fun h => u (h.elim (fun z => q _ z.2) (fun z => p _ z.2)),
          fun h => v (h.elim (fun z => q _ z.2) (fun z => p _ z.2))⟩
      obtain ⟨a,b,n,u,v⟩ := y.miss
      exact ⟨a,b,n,fun h => h.elim (fun z => u z.2) (fun z => q z.1),
        fun h => h.elim (fun z => v z.2) (fun z => q z.1)⟩
    obtain ⟨a,b,n,u,v⟩ := x.miss
    exact ⟨a,b,n,fun h => h.elim (fun z => p z.1) (fun z => u z.2),
      fun h => h.elim (fun z => p z.1) (fun z => v z.2)⟩

theorem exchangeMono (x y : E r) : Mono (exchangeMap x y) := by
  rintro t s h a (⟨u,z⟩|⟨u,z⟩)
  · exact .inl ⟨tr u h,z⟩
  exact .inr ⟨tr u h,z⟩

private def flipAt (i j k : Fin r) := if k = i then j else if k = j then i else k

private theorem flipTwice (i j k : Fin r) : flipAt i j (flipAt i j k) = k := by
  by_cases e : i = j
  · subst j; by_cases a : k = i <;> simp [flipAt,a]
  by_cases a : k = i
  · subst k; simp [flipAt,Ne.symm e]
  by_cases b : k = j
  · subst k; simp [flipAt,Ne.symm e]
  simp [flipAt,a,b]

private theorem flipFrame {a : Label r} {v : Fin r → Label r}
    (f : Frame a v) (i j : Fin r) : Frame a (fun k => v (flipAt i j k)) := by
  constructor
  · intro k l e
    have q := congrArg (flipAt i j) (f.inj e)
    simpa only [flipTwice] using q
  · intro k; exact f.avoid _
  intro b ne
  obtain ⟨k,e⟩ := f.onto b ne
  exact ⟨flipAt i j k,by rw [flipTwice,e]⟩

private theorem uniqueAt {h : 2 ≤ r} {t : Fin r → E r}
    {a : Label r} {v : Fin r → Label r} (f : Frame a v)
    (e : ∀ i, t i = atom h (v i)) (nz : ∃ b, x.has b)
    {i k} (p : x ≤ t i) (q : x ≤ t k) : i = k := by
  obtain ⟨b,u⟩ := nz
  rw [e] at p q
  exact f.inj ((show b = v i from p b u).symm.trans (q b u))

theorem exchangePres (h : 2 ≤ r) (T : Tests r (E r)) (eq : T.rel = Rel h)
    (nx : ∃ b, x.has b) (ny : ∃ b, y.has b) : Pres h (exchangeMap x y) := by
  rintro j t (⟨w,z⟩|⟨a,v,l,f,e⟩)
  · exact .inl ⟨_,fun k => exchangeMono x y (z k)⟩
  by_cases px : ∃ i, x ≤ t i
  · by_cases py : ∃ i, y ≤ t i
    · obtain ⟨i,p⟩ := px
      obtain ⟨k,q⟩ := py
      have moved : Rel h j (fun s => t (flipAt i k s)) :=
        .inr ⟨a,_,l,flipFrame f i k,fun _ => e _⟩
      rw [← eq] at moved ⊢
      apply T.lower moved
      rintro s b (⟨u,z⟩|⟨u,z⟩)
      · rw [uniqueAt f e nx u p]
        simpa only [flipAt,ite_true] using q b z
      rw [uniqueAt f e ny u q]
      have w : flipAt i k k = i := by unfold flipAt; split <;> simp [*]
      rw [w]
      exact p b z
    left
    refine ⟨y,?_⟩
    rintro i b (⟨_,z⟩|⟨u,_⟩)
    · exact z
    exact (py ⟨i,u⟩).elim
  left
  refine ⟨x,?_⟩
  rintro i b (⟨u,_⟩|⟨_,z⟩)
  · exact (px ⟨i,u⟩).elim
  exact z

theorem exchange (h : 2 ≤ r) (T : Tests r (E r)) (eq : T.rel = Rel h)
    (x : E r) (ne : x ≠ zero h) :
    ∃ y f, y ≠ x ∧ Mono f ∧ Pres h f ∧ f x = y ∧ f y = x := by
  have nz : ∃ b, x.has b := Classical.byContradiction fun no =>
    ne (ext fun b => ⟨fun hb => (no ⟨b,hb⟩).elim,fun hb => False.elim hb⟩)
  obtain ⟨a,_,_,ha,_⟩ := x.miss
  let y := atom h a
  have yx : ¬ y ≤ x := fun h => ha (h a rfl)
  have xy : ¬ x ≤ y := by
    obtain ⟨b,k⟩ := nz
    intro l
    exact ha ((show b = a from l _ k) ▸ k)
  refine ⟨y,exchangeMap x y,fun e => yx (e ▸ rr),exchangeMono x y,
    exchangePres h T eq nz ⟨a,rfl⟩,ext fun b => ?_,ext fun b => ?_⟩
  · exact ⟨fun z => z.elim (fun u => u.2) (fun u => (yx u.1).elim),fun z => .inl ⟨rr,z⟩⟩
  exact ⟨fun z => z.elim (fun u => (xy u.1).elim) (fun u => u.2),fun z => .inr ⟨rr,z⟩⟩

end Independent.Uniform.Ground
