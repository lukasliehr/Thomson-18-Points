import T18.GlobalFirst
import T18.GlobalColumns

/-! The actual ratio data for all five boxes used by the first degree-five record.
Each segment is closed. Endpoints are rounded outwards on the 10^-9 grid. -/
noncomputable section
namespace Thomson18.Zonal.Lanes.First
open Thomson18.Zonal.Basis Finset

abbrev Box := Fin 5
abbrev Segment := Fin 16

def lo (b : Box) : ℤ := ![715541752,1536229149,1224744871,1131370849,1131370849] b
def hi (b : Box) : ℤ := ![1122497217,2000000001,1858063509,1836305626,1827487514] b

def cut (b : Box) (s : ℕ) : ℤ := 16*lo b + s*(hi b-lo b)
def left (b : Box) (s : Segment) := cut b s.val
def right (b : Box) (s : Segment) := cut b (s.val+1)

def row (s : Segment) (j : J) : Row := ⟨12*s.val + j.val, by omega⟩
def p' (b : Box) (s : Segment) (j : J) (i : Order) : ℤ := val (p b i) (row s j)
def q' (b : Box) (s : Segment) (j : J) : ℤ := val (q b) (row s j)

def testRow (b : Box) (s : Segment) (j : J) : Bool :=
  let a := left b s
  let c := right b s
  let d := den a c j
  decide (0 < d) && decide (q' b s j * d ≤ 2^26 * num a c 0 j) &&
    every (fun i : Order =>
      let u := 2^26 * num a c (i.val+1) j
      decide (p' b s j i * d ≤ u) && decide (u ≤ (p' b s j i+1) * d))

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem check_0 : every (fun s => every (testRow 0 s)) = true := by decide +kernel
theorem check_1 : every (fun s => every (testRow 1 s)) = true := by decide +kernel
theorem check_2 : every (fun s => every (testRow 2 s)) = true := by decide +kernel
theorem check_3 : every (fun s => every (testRow 3 s)) = true := by decide +kernel
theorem check_4 : every (fun s => every (testRow 4 s)) = true := by decide +kernel

theorem rows (b : Box) (s : Segment) (j : J) : testRow b s j = true :=
  let e : every (fun t => every (testRow b t)) = true := by
    fin_cases b
    · exact check_0
    · exact check_1
    · exact check_2
    · exact check_3
    · exact check_4
  every_spec (every_spec e s) j

theorem den_pos (b : Box) (s : Segment) (j : J) :
    0 < den (left b s) (right b s) j :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (rows b s j)).1).1

theorem base_low (b : Box) (s : Segment) (j : J) :
    q' b s j * den (left b s) (right b s) j ≤ 2^26 * num (left b s) (right b s) 0 j :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (rows b s j)).1).2

theorem bounds (b : Box) (s : Segment) (j : J) (i : Order) :
    p' b s j i * den (left b s) (right b s) j ≤
      2^26 * num (left b s) (right b s) (i.val+1) j ∧
    2^26 * num (left b s) (right b s) (i.val+1) j ≤
      (p' b s j i+1) * den (left b s) (right b s) j :=
  let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp
    (every_spec (Bool.and_eq_true_iff.mp (rows b s j)).2 i)
  ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩

