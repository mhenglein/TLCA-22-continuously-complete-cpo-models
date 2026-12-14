import Std

/-! Conservative integer arithmetic for the second count of omissions.
All weights are rounded down before addition. Selecting the local
weights and relating their sum to the budget remain explicit premises. -/
namespace OmissionCost

def scale : Nat := 1000000

def outer (m j : Nat) := scale / (m-j)

/-- Remove 1/(m-2) before the second division at r = 9.
Use the positive rational difference, not a difference of floors. -/
def inner (m r j : Nat) :=
  if r = 9 then scale * (j-2) / ((m-j)*(m-2)*(r-j))
  else scale / ((m-j)*(r-j))

/-- Inner selection in the absence of a free five-set. The five-colour
row charges singleton families only once and takes minima elsewhere. -/
def six (m r : Nat) : List Nat :=
  let a := inner m r 2
  let b := inner m r 3
  let c := inner m r 4
  let d := inner m r 5
  let e := inner m r 6
  let largest := 3*d + 3*c + 12*b + 11*a
  if r = 7 then [largest, 6*d + 10*b + 10*a] else
  [largest,
   2*d + 3*e + b + 6*min c (2*b) + 3*min d (2*b) + 3*a + 6*min b (2*a) + min c (2*a),
   6*d + 10*b + 12*a,
   6*d + 5*c + 5*b + 11*a,
   6*d + 6*c + 4*b + 10*a,
   7*d + 10*b + 10*a,
   7*e + 8*b + 9*a]

/-- One of these costs applies at cover size r when at least eight
incident values occur. The first alternative uses a free five-set. -/
def lifted (m r : Nat) : List Nat :=
  let v := outer m
  let base := r*v (r-1) + (if r = 7 then v 7 else 0)
  let free := base + 15*v 4 + 20*v 3 + (if r = 7 then 15 else 14)*v 2
  let separate := if r = 9 then 45*v 2 else 0
  free :: (six m r).map (fun w => base + separate + r*w)

/-- The larger covers need only the previous rank bound. -/
def large (m r : Nat) := r*outer m (r-1) + (62-2*r)*outer m 2

def costs (m : Nat) : List Nat :=
  let v := outer m
  [6*v 5 + 15*v 4 + 20*v 3 + 23*v 2,
   4*v 7 + 8*v 6 + 12*v 5 + 14*v 4 + 12*v 3 + 6*v 2,
   7*v 6 + 15*v 4 + 20*v 3 + 17*v 2,
   7*v 6 + 9*v 5 + 15*v 4 + 11*v 3 + 15*v 2,
   8*v 6 + v 5 + 14*v 4 + 20*v 3 + 15*v 2] ++
  ([7,8,9,10,11].filter (· < m)).flatMap (lifted m) ++
  (List.range (m-12)).map (fun x => large m (12+x))

def passes (m : Nat) :=
  (costs m).all (fun w => decide (107*scale < (2*m+1)*scale + m*w))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem margins : ((List.range 25).map (9+·)).all passes = true := by decide

theorem gap {m w : Nat} (lo : 9 ≤ m) (hi : m ≤ 33) (cost : w ∈ costs m) :
    107*scale < (2*m+1)*scale + m*w := by
  have range : m ∈ (List.range 25).map (9+·) :=
    List.mem_map.mpr ⟨m-9,List.mem_range.mpr (by omega),by omega⟩
  have h : passes m = true := List.all_eq_true.mp margins m range
  exact of_decide_eq_true (List.all_eq_true.mp h w cost)

/-- w is a lower bound at a label with no more than the average charge. -/
theorem count {m w n : Nat} (lo : 9 ≤ m) (hi : m ≤ 33) (cost : w ∈ costs m)
    (budget : (2*m+1)*scale + m*w ≤ n*scale) : 108 ≤ n := by
  have h := gap lo hi cost
  unfold scale at h budget
  omega

/-- Dropping the gain for a six-cover fails at fourteen labels. -/
theorem control :
    let v := outer 14
    let w := 8*v 6 + 15*v 4 + 20*v 3 + 15*v 2
    29*scale + 14*w ≤ 107*scale ∧ 107*scale < 29*scale + 14*(w+v 5-v 4) := by
  decide

end OmissionCost
