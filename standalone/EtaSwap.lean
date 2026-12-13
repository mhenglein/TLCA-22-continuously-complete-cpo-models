import EtaExample

/-! The order forgets the names of the two relations. A row must
preserve each separately, so it cannot exchange them. -/
namespace Independent.Eta
open Web (Token Label)
open Web.Token Web.Label

def swap : Label → Label
  | A => A
  | B => C
  | C => B

def perm : Token → Token
  | atom l => atom (swap l)
  | rule u a => rule (u.map perm) (perm a)

theorem twice (a : Token) : perm (perm a) = a := by
  cases a with
  | atom i => cases i <;> simp [perm,swap]
  | rule u a =>
    simp only [perm,List.map_map,twice a]
    have h : u.map (perm ∘ perm) = u.map id :=
      List.map_congr_left fun i hi => twice i
    rw [h,List.map_id]
termination_by sizeOf a
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hi; omega)

theorem inputs (a : Token) : need (perm a) = (need a).map perm := by
  cases a <;> simp [perm,need]

theorem output (a : Token) : out (perm a) = perm (out a) := by
  cases a <;> simp [perm,out]

private theorem mapped {P Q : Token → Token → Prop} {u v : List Token}
    (h : ∀ i, i ∈ u → ∀ j, j ∈ v → (P (perm i) (perm j) ↔ Q i j)) :
    Cross P (u.map perm) (v.map perm) ↔ Cross Q u v := by
  constructor
  · exact fun p i hi j hj => (h i hi j hj).mp
      (p _ (List.mem_map_of_mem hi) _ (List.mem_map_of_mem hj))
  · intro q i hi j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    exact (h a ha b hb).mpr (q a ha b hb)

theorem exchange (c : Bool) (a b : Token) :
    R .fork c (perm a) (perm b) ↔ R .fork (!c) a b := by
  cases a with
  | atom i =>
    cases b with
    | atom j => cases i <;> cases j <;> cases c <;> simp [R,perm,swap,Edge]
    | rule v b =>
      simp only [perm,R]
      simpa only [perm] using exchange c (atom i) b
  | rule u a =>
    cases b with
    | atom j =>
      simp only [perm,R]
      simpa only [perm] using exchange c a (atom j)
    | rule v b =>
      simp only [perm,R]
      exact imp_congr (mapped (fun i hi j hj => exchange c i j)) (exchange c a b)
termination_by sizeOf a + sizeOf b
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hi; have := List.sizeOf_lt_of_mem hj; omega)

theorem bothPerm (a b : Token) : Both .fork (perm a) (perm b) ↔ Both .fork a b := by
  simp [Both,exchange,Bool.forall_bool,and_comm]

theorem permCo (a b : Token) : Co .fork (perm a) (perm b) ↔ Co .fork a b := by
  cases a with
  | atom i =>
    cases b with
    | atom j => cases i <;> cases j <;> simp [Co,perm,swap]
    | rule v b =>
      rw [coLaw,coLaw (a := atom i),bothPerm,inputs,inputs,output,output]
      simp only [need,out,List.map_nil,Cross,List.not_mem_nil,false_implies,implies_true,
        forall_const]
      exact and_congr_right fun _ => permCo (atom i) b
  | rule u a =>
    cases b with
    | atom j =>
      rw [coLaw,coLaw (a := rule u a),bothPerm,inputs,inputs,output,output]
      simp only [need,out,List.map_nil,Cross,List.not_mem_nil,false_implies,implies_true,
        forall_const]
      exact and_congr_right fun _ => permCo a (atom j)
    | rule v b =>
      rw [coLaw,coLaw (a := rule u a),bothPerm,inputs,inputs,output,output]
      simp only [need,out]
      exact and_congr_right fun _ =>
        imp_congr (mapped (fun i hi j hj => permCo i j)) (permCo a b)
termination_by sizeOf a + sizeOf b
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hi; have := List.sizeOf_lt_of_mem hj; omega)

theorem permGood (a : Token) (h : Good .fork a) : Good .fork (perm a) := by
  cases a with
  | atom => simp [perm,Good]
  | rule u a =>
    rw [Good] at h
    rw [perm,Good]
    refine ⟨permGood a h.1,?_,(mapped (fun i _ j _ => permCo i j)).mpr h.2.2⟩
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    exact permGood i (h.2.1 _ hi)
termination_by sizeOf a
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hi; omega)

theorem permEnt {a b} (h : Ent a b) : Ent (perm a) (perm b) := by
  induction h with
  | id => exact .id _
  | trans _ _ ih jh => exact .trans ih jh
  | arrow w p _ _ ih jh =>
    apply Ent.step
    · rw [inputs,inputs]
      intro t ht
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
      obtain ⟨j,hj,k⟩ := p i hi
      exact ⟨perm j,List.mem_map_of_mem hj,ih i j k⟩
    · rw [output,output]
      exact jh

def flip (x : Point .fork) : Point .fork where
  has t := x.has (perm t)
  good := fun i h => by simpa only [twice] using permGood (perm i) (x.good h)
  close := fun i j h e g => x.close h (permEnt e) (permGood j g)
  ok := fun i j p q => (permCo i j).mp (x.ok p q)

theorem flipTwice (x) : flip (flip x) = x := by
  have iff (t) : (flip (flip x)).has t ↔ x.has t := by
    change x.has (perm (perm t)) ↔ _
    rw [twice]
  exact Pos.anti (fun _ => (iff _).mp) (fun _ => (iff _).mpr)

theorem flipCont : Cont flip := by
  refine ⟨fun _ _ h _ k => h k,?_⟩
  intro ι s x d l y hy t h
  obtain ⟨i,k⟩ := occurs d l (t := perm t) h
  exact hy i k

theorem flipLetter (l : Label) : flip (letter l) = letter (swap l) := by
  apply Pos.anti
  · rintro t ⟨g,i,hi,e⟩
    obtain rfl := List.mem_singleton.mp hi
    refine (letter _).close (hit _) ?_ ?_
    · simpa only [twice,perm] using permEnt e
    · simpa only [twice] using permGood _ g
  · apply baseLe (single _)
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    change (letter (w := .fork) l).has (perm (atom (swap l)))
    cases l <;> simp only [perm,swap] <;> exact hit _

theorem commutes (p x : Point .fork) : flip (p ⬝ x) = flip p ⬝ flip x := by
  apply Pos.anti
  · rintro t ⟨u,k,h⟩
    refine ⟨u.map perm,?_,?_⟩
    · change p.has (perm (rule (u.map perm) t))
      have l : (u.map perm).map perm = u := by
        rw [List.map_map]
        exact (List.map_congr_left (l := u) (g := id) fun i _ => twice i).trans (List.map_id _)
      rwa [perm,l]
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      change x.has (perm (perm i))
      rw [twice]
      exact h _ hi
  · rintro t ⟨u,k,h⟩
    change p.has (perm (rule u t)) at k
    rw [perm] at k
    refine ⟨u.map perm,k,?_⟩
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact h _ hi

theorem flipMissing : ¬ Realized flip := by
  intro r
  have k := (criterion flip).mp r |>.2 ab
  rw [flipLetter,flipLetter] at k
  exact ac k

theorem automorphism :
    Cont flip ∧ (∀ x, flip (flip x) = x) ∧
    (∀ p x, flip (p ⬝ x) = flip p ⬝ flip x) ∧ ¬ Realized flip :=
  ⟨flipCont,flipTwice,commutes,flipMissing⟩

/-- An automorphism of application commutes with abstraction here
because rows determine points and every argument has a preimage. -/
theorem equivariant (t : Tm) (ρ : Env .fork) :
    flip (interp.val t ρ) = interp.val t (fun i => flip (ρ i)) := by
  induction t generalizing ρ with
  | var => rfl
  | app a b ih jh => rw [interp.app,commutes,ih,jh,interp.app]
  | lam b ih =>
    apply extensional
    intro x
    have step := commutes (interp.val (.lam b) ρ) (flip x)
    rw [flipTwice,interp.beta,ih] at step
    rw [← step,interp.beta]
    apply congrArg (interp.val b)
    funext i
    cases i with
    | zero => exact flipTwice x
    | succ => rfl

theorem fixes {t : Tm} (h : Tm.Closed t) (ρ : Env .fork) :
    flip (interp.val t ρ) = interp.val t ρ :=
  (equivariant t ρ).trans (interp.closed ρ h _)

theorem movesB : flip (letter B) ≠ letter B := by
  rw [flipLetter]
  exact different (by intro e; cases e)

theorem unnamed (ρ : Env .fork) : ¬ ∃ t, Tm.Closed t ∧ interp.val t ρ = letter B := by
  rintro ⟨t,h,e⟩
  apply movesB
  rw [← e,fixes h]

/-- Insert the unrepresented symmetry before the missing three-valued map.
The result just retains the principal point of A or C if present. -/
def keep (x : Point .fork) : Point .fork := three (flip x)

theorem keepBelow (x : Point .fork) : keep x ≤ x := by
  rintro t (k|k)
  · have a : x.has (atom A) := by
      have h : x.has (perm (atom A)) := k.1
      simpa only [perm,swap] using h
    exact baseLe (single A) (fun i hi => (List.mem_singleton.mp hi).symm ▸ a) k.2
  · have c : x.has (atom C) := by
      have h : x.has (perm (atom B)) := k.1
      simpa only [perm,swap] using h
    exact baseLe (single C) (fun i hi => (List.mem_singleton.mp hi).symm ▸ c) k.2

theorem keepRow : Realized keep :=
  (criterion keep).mpr ⟨threeCont.comp flipCont,
    fun _ x y r _ _ p q => r (keepBelow x p) (keepBelow y q)⟩

/-- Even the range and the restriction to all closed inputs together
fail to detect whether a continuous self-map is represented. -/
theorem sameObservations :
    Realized keep ∧ ¬ Realized (three (w := .fork)) ∧ Cont keep ∧ Cont (three (w := .fork)) ∧
    (∀ y, (∃ x, keep x = y) ↔ (∃ x, three x = y)) ∧
    (∀ t, Tm.Closed t → ∀ ρ, keep (interp.val t ρ) = three (interp.val t ρ)) ∧
    keep (letter B) ≠ three (letter B) := by
  refine ⟨keepRow,missing.2,threeCont.comp flipCont,threeCont,?_,?_,?_⟩
  · intro y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨flip x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨flip x,by rw [keep,flipTwice]⟩
  · intro t h ρ
    rw [keep,fixes h]
  · intro e
    have l := keepBelow (letter B)
    rw [e,values.2.2] at l
    cases one (hit B) (l (hit C))

end Independent.Eta
