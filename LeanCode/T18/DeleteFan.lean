import T18.DeleteToggle

/-!
An unordered sweep of the packed adjacency rows. Only the lower
triangle is processed, even in the recursive case. At a budget n+1
the shifted excess η+(8-2n) reuses the order-five mask theorem.
-/

noncomputable section
open CAP CAP.Enum
open Thomson18.Drawing
open Thomson18.Queue (Vertex edge vertex)
open Thomson18.Generation (edge_sym)
open Thomson18.Sweep (joint)
namespace Thomson18.Deletion.Forest

variable {g : Graph} {i j : Vertex} {eta four bar n : ℕ}

structure Eligible (g : Graph) (eta four bar : ℕ) (i j : Vertex) : Prop where
  adj : edge g i j = true
  left : 5 ≤ Rank.degree g i
  right : 5 ≤ Rank.degree g j
  price : bar ≤ Trail.offer g i j
  count : four + Trail.low (Rank.degree g i-1) + Trail.low (Rank.degree g j-1) ≤ 6
  spare : eta ≤ 8 + Trail.high (Rank.degree g i-1) + Trail.high (Rank.degree g j-1)

theorem Eligible.symm (e : Eligible g eta four bar i j) : Eligible g eta four bar j i :=
  ⟨(edge_sym _ _ _).trans e.adj,e.right,e.left,e.price.trans_eq (Trail.grade_comm _ _),
    (Nat.add_right_comm _ _ _).trans_le e.count,e.spare.trans_eq (Nat.add_right_comm _ _ _)⟩

theorem required {r : ℕ} {z : Vertex} (len : n+1 ≤ 5)
    (trial : Trail.trial g (n+1) r z i j = true)
    (budget : Trail.budget g n i j = true) :
    Eligible g (Trail.total g + (8-2*n)) (Deletion.fours g) (Trail.lower g (n+1) z) i j ∧
    Trail.offer g i j ≤ r ∧ Rank.common g i j = 2 :=
  have ⟨top,need⟩ := Bool.and_eq_true_iff.mp trial
  have ⟨front,upper⟩ := Bool.and_eq_true_iff.mp top
  have ⟨adj,lower⟩ := Bool.and_eq_true_iff.mp front
  have ⟨edges,count⟩ := Bool.and_eq_true_iff.mp need
  have ⟨lh,rh⟩ := Bool.and_eq_true_iff.mp edges
  have left := (Bool.and_eq_true_iff.mp lh).2
  have ⟨few,cap⟩ := Bool.and_eq_true_iff.mp budget
  have spare : Trail.total g ≤ 2*n + Trail.high (Rank.degree g i-1) +
      Trail.high (Rank.degree g j-1) := Nat.ble_eq.mp cap
  ⟨⟨adj,Nat.ble_eq.mp left,Nat.ble_eq.mp rh,Nat.ble_eq.mp lower,Nat.ble_eq.mp few,
    by omega⟩,Nat.ble_eq.mp upper,eq_of_beq count⟩

def consume (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,m => Nat.beq m 0
  | n+1,m => Nat.beq m 0 || frcN (Strip.pick m) fun j =>
      f j && consume f n (Strip.toggle m j)

theorem consume_ok (f : ℕ → Bool) (k : ℕ) :
    ∀ n m, consume f n m = true → m.testBit k = true → f k = true
  | 0,_,h,on => False.elim (Strip.nonzero on h)
  | n+1,m,h,on =>
    have sent := (Bool.or_eq_true_iff.mp h).resolve_left (Strip.nonzero on)
    have pair : f (Strip.pick m) = true ∧ consume f n (Strip.toggle m (Strip.pick m)) = true :=
      Bool.and_eq_true_iff.mp sent
    if eq : Strip.pick m = k then (congrArg f eq).symm.trans pair.1
    else consume_ok f k n _ pair.2 (Strip.keep on eq)

def gate (test : ℕ → Bool) (make : ℕ → ℕ) (eta four d : ℕ) :=
  frcN d fun x => !Strip.active x eta four || frcN (make x) test

theorem gate_ok (test : ℕ → Bool) (make : ℕ → ℕ) (d x : ℕ) (eq : d = x)
    (act : Strip.active x eta four = true) (ok : gate test make eta four d = true) :
    test (make x) = true :=
  have t : (!Strip.active d eta four || frcN (make d) test) = true := ok
  have u : Strip.active d eta four = true := eq.symm ▸ act
  have q := (Bool.or_eq_true_iff.mp t).resolve_left (by simp [u])
  (congrArg (fun v => test (make v)) eq).symm.trans (Strip.force_ok (make d) test q)

abbrev Test := Vertex → Vertex → Bool

def line (f : Test) (a levels eta four bar i : ℕ) :=
  gate (fun m => consume (fun j => f (vertex i) (vertex j)) 18 (Nat.land m (mask i)))
    (fun d => Strip.maskAt a levels eta four bar d i) eta four (Strip.dv a i)

def sweep (f : Test) (a eta four bar : ℕ) :=
  frcN (Strip.strata a 18) fun s => allBelow (line f a s eta four bar) 18

theorem mask_bit (e : Eligible g eta four bar i j) :
    (Strip.maskAt (Strip.unpack g) (Strip.strata (Strip.unpack g) 18)
      eta four bar (Rank.degree g i) i.val).testBit j.val = true :=
  have need := (Strip.required_lt e.right e.price e.count e.spare).trans_eq (Strip.degree_eq g j).symm
  (Nat.testBit_and _ _ _).trans (Bool.and_eq_true_iff.mpr
    ⟨(Strip.bit_eq g i j).trans e.adj,Strip.reaches _ _ j need⟩)

theorem below {m : ℕ} (on : m.testBit j.val = true) (h : j.val < i.val) :
    (Nat.land m (mask i.val)).testBit j.val = true :=
  have bit : (mask i.val).testBit j.val = true :=
    by simp only [mask_eq,Nat.testBit_two_pow_sub_one,decide_eq_true h]
  (Nat.testBit_and _ _ _).trans (Bool.and_eq_true_iff.mpr ⟨on,bit⟩)

theorem vertex_id (i : Vertex) : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem one_side {f : Test} (h : sweep f (Strip.unpack g) eta four bar = true)
    (e : Eligible g eta four bar i j) (lt : j.val < i.val) : f i j = true :=
  let a := Strip.unpack g
  let test := fun m => consume (fun k => f (vertex i.val) (vertex k)) 18 (Nat.land m (mask i.val))
  let make := fun d => Strip.maskAt a (Strip.strata a 18) eta four bar d i.val
  have all := Strip.force_ok (Strip.strata a 18) (fun s =>
    allBelow (line f a s eta four bar) 18) h
  have row := (allBelow_iff _ _).mp all i.val i.isLt
  have act := Strip.active_of e.left e.count e.spare
  have run := gate_ok test make _ _ (Strip.degree_eq g i) act row
  have bit := below (i := i) (j := j) (mask_bit e) lt
  have out := consume_ok (fun k => f (vertex i.val) (vertex k)) j.val 18
    (Nat.land (make (Rank.degree g i)) (mask i.val)) run bit
  (congrArg₂ f (vertex_id i) (vertex_id j)).symm.trans out

theorem query {f : Test} (h : sweep f (Strip.unpack g) eta four bar = true)
    (sym : ∀ x y, f x y = f y x) (e : Eligible g eta four bar i j) : f i j = true :=
  if lt : j.val < i.val then one_side h e lt
  else
    have ne : i.val ≠ j.val := fun eq =>
      have a := e.adj
      by simp [Fin.ext eq,edge,Nat.blt_eq] at a
    (sym i j).trans (one_side h e.symm (lt_of_le_of_ne (le_of_not_gt lt) ne))

#print axioms query
end Thomson18.Deletion.Forest

