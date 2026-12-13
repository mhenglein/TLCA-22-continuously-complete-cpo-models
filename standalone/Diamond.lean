import Parallel

/-! Parallel βη reduction is diamond. The two overlaps with η are
handled explicitly, including the case where its shifted function is a λ. -/
namespace Independent.Tm

def vol : Tm → Nat
  | .var _ => 1
  | .lam t => vol t + 1
  | .app f a => vol f + vol a + 1

theorem volShift (k) (t) : vol (shift k t) = vol t := by
  induction t generalizing k <;> simp_all [vol,shift]

def expand (r) := app (shift 0 r) (var 0)

theorem expandVol (r) : vol (expand r) = vol r + 2 := by
  rw [expand,vol,vol,volShift]

theorem expInj {s t} (e : expand s = expand t) : s = t := by
  have h := congrArg (substTop I) (app.inj e).1
  rwa [unshift,unshift] at h

variable {p q r s t u v : Tm}

theorem Red.atLam (h : Red (.lam t) u) :
    (∃ b, u = .lam b ∧ Red t b) ∨ ∃ r, t = expand r ∧ Red r u := by
  obtain ⟨_,k⟩ := h
  cases k with
  | lam j => exact .inl ⟨_,rfl,_,j⟩
  | eta j => exact .inr ⟨_,rfl,_,j⟩

theorem Red.atApp (h : Red (.app p q) u) :
    (∃ a b, u = .app a b ∧ Red p a ∧ Red q b) ∨
    (∃ b c d, p = .lam b ∧ u = substTop d c ∧ Red b c ∧ Red q d) := by
  obtain ⟨_,k⟩ := h
  cases k with
  | app j l => exact .inl ⟨_,_,rfl,⟨_,j⟩,⟨_,l⟩⟩
  | beta j l => exact .inr ⟨_,_,_,rfl,rfl,⟨_,j⟩,⟨_,l⟩⟩

theorem Red.atVar {i} (h : Red (.var i) v) : v = .var i := by
  obtain ⟨_,k⟩ := h
  cases k
  rfl

theorem Red.atExp (h : Red (expand r) v) :
    (∃ s, v = expand s ∧ Red r s) ∨ ∃ b, r = .lam b ∧ Red b v := by
  rcases Red.atApp h with ⟨a,b,rfl,i,j⟩ | ⟨b,c,d,e,rfl,i,j⟩
  · obtain ⟨s,rfl,k⟩ := i.back
    exact .inl ⟨s,by rw [j.atVar]; rfl,k⟩
  · rw [j.atVar]
    cases r <;> simp only [shift] at e
    · contradiction
    · contradiction
    · rename_i a
      cases e
      have k := i.inst (.refl (.var 0))
      rw [under] at k
      exact .inr ⟨a,rfl,k⟩

def Peak (u v) := ∃ w, Red u w ∧ Red v w
def Diamond (t) := ∀ ⦃u v⦄, Red t u → Red t v → Peak u v
theorem Peak.flip (h : Peak u v) : Peak v u := by
  obtain ⟨w,a,b⟩ := h
  exact ⟨w,b,a⟩

theorem wrap (h : Diamond r) (a : Red r u) (b : Red (expand r) v) :
    Peak u (.lam v) := by
  rcases b.atExp with ⟨s,rfl,e⟩ | ⟨s,rfl,e⟩
  · obtain ⟨w,i,j⟩ := h a e
    exact ⟨w,i,j.eta⟩
  · exact h a e.lam

/-- β at the root versus congruence. An η at the function can expose a
smaller copy of exactly this overlap. -/
theorem bridge (b : Tm) (ih : ∀ r, vol r ≤ vol b → Diamond r)
    {c f x y} (i : Red b c) (j : Red (.lam b) f) (h : Peak x y) :
    Peak (substTop x c) (.app f y) := by
  rcases j.atLam with ⟨t,rfl,k⟩ | ⟨r,rfl,k⟩
  · obtain ⟨w,l,m⟩ := ih b (Nat.le_refl _) i k
    obtain ⟨z,a,d⟩ := h
    exact ⟨_,l.inst a,m.beta d⟩
  · rcases i.atExp with ⟨s,rfl,l⟩ | ⟨a,rfl,l⟩
    · obtain ⟨w,m,n⟩ := ih r (by rw [expandVol]; omega) l k
      obtain ⟨z,a,d⟩ := h
      have e : substTop x (expand s) = .app s x :=
        congrArg (fun t => app t x) (unshift x s)
      rw [e]
      exact ⟨_,m.app a,n.app d⟩
    · exact bridge a (fun r v => ih r (by rw [expandVol,vol]; omega)) l k h
termination_by vol b
decreasing_by subst_vars; simp only [expandVol,vol]; omega

theorem diamond (t : Tm) : Diamond t := by
  suffices ∀ n r, vol r ≤ n → Diamond r from this (vol t) _ (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro r h
    cases r <;> simp [vol] at h
  | succ n ih =>
    intro r h u v i j
    cases r with
    | var k =>
      rw [i.atVar,j.atVar]
      exact ⟨_,.refl _,.refl _⟩
    | lam b =>
      rw [vol] at h
      rcases i.atLam with ⟨a,rfl,k⟩ | ⟨r,e,k⟩ <;>
        rcases j.atLam with ⟨d,rfl,l⟩ | ⟨s,e',l⟩
      · obtain ⟨w,x,y⟩ := ih b (by omega) k l
        exact ⟨_,x.lam,y.lam⟩
      · subst b
        rw [expandVol] at h
        exact (wrap (ih s (by omega)) l k).flip
      · subst b
        rw [expandVol] at h
        exact wrap (ih r (by omega)) k l
      · subst b
        have m := expInj e'
        subst s
        rw [expandVol] at h
        exact ih r (by omega) k l
    | app f a =>
      rw [vol] at h
      have arg := ih a (by omega)
      rcases i.atApp with ⟨f',a',rfl,k,p⟩ | ⟨b,c,d,e,rfl,k,p⟩ <;>
        rcases j.atApp with ⟨f'',a'',rfl,l,q⟩ | ⟨b',c',d',e',rfl,l,q⟩
      · obtain ⟨_,g,r⟩ := ih f (by omega) k l
        obtain ⟨_,s,t⟩ := arg p q
        exact ⟨_,g.app s,r.app t⟩
      · subst f
        rw [vol] at h
        exact (bridge b' (fun r v => ih r (by omega)) l k (arg q p)).flip
      · subst f
        rw [vol] at h
        exact bridge b (fun r v => ih r (by omega)) k l (arg p q)
      · subst f
        cases e'
        rw [vol] at h
        obtain ⟨_,g,r⟩ := ih b (by omega) k l
        obtain ⟨_,s,t⟩ := arg p q
        exact ⟨_,g.inst s,r.inst t⟩

end Independent.Tm
