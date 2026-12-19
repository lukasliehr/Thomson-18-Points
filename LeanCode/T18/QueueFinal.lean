import T18.QueueFinalData
import T18.QueueSound
import T18.Penalty

/-! The last queue. Validate domain containment using both endpoints.
Verify each of the 459 signed coefficients of the penalty against the
same centers that are compared to the exact configuration. -/

namespace Thomson18.Queue
noncomputable section
open CAP.Enum

def contained (inner outer : ℕ) : Bool :=
  allPairs fun i j => if Nat.blt i.val j.val then
    let a := ends inner i j
    let b := ends outer i j
    Nat.ble b.1 a.1 && Nat.ble a.2 b.2
  else true

def finalOK (r : Row) : Bool :=
  match r.route with
  | .common => contained r.box deletionBox
  | .direct => solos.any (fun p => p.1 == r.graph && contained r.box p.2)
  | _ => true

def coeff (i j : Vertex) (k : ℕ) : ℤ :=
  (Nat.land (2^84-1) (Nat.shiftRight extras (84 * (3 * pairNo i j + k))) : ℕ) - (2^82 : ℤ)

def eqs (i j : Vertex) : Bool :=
  if Nat.blt i.val j.val then
    let a := Centers.target i j
    (coeff i j 0 == -(a*a)) && ((coeff i j 1 == 2*a) && (coeff i j 2 == -1))
  else true

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
theorem domain_check : allList finalOK records = true := by decide +kernel
theorem penalty_check : allPairs eqs = true := by decide +kernel

theorem in_box {x y : ℕ} (h : contained x y = true) {i j : Vertex} (hij : i < j) :
    (ends y i j).1 ≤ (ends x i j).1 ∧ (ends x i j).2 ≤ (ends y i j).2 :=
  have ht := Nat.blt_eq.mpr (show i.val < j.val from hij)
  by simpa only [ht, if_true, Bool.and_eq_true_iff, Nat.ble_eq] using allPairs_sound h i j

theorem common_sub {r : Row} (hr : r ∈ records) (h : r.route = .common) :
    contained r.box deletionBox = true := by
  simpa only [finalOK, h] using (allList_iff _ _).mp domain_check r hr

theorem direct_sub {r : Row} (hr : r ∈ records) (h : r.route = .direct) :
    ∃ p ∈ solos, p.1 = r.graph ∧ contained r.box p.2 = true := by
  simpa only [finalOK, h, List.any_eq_true, Bool.and_eq_true_iff, beq_iff_eq]
    using (allList_iff _ _).mp domain_check r hr

theorem coeff_spec (i j : Vertex) (h : i < j) :
    coeff i j 0 = -(Centers.target i j * Centers.target i j) ∧
    coeff i j 1 = 2 * Centers.target i j ∧ coeff i j 2 = -1 :=
  have ht := Nat.blt_eq.mpr (show i.val < j.val from h)
  by simpa only [eqs, ht, if_true, Bool.and_eq_true_iff, beq_iff_eq]
    using allPairs_sound penalty_check i j

def extra (i j : Vertex) (x : ℝ) : ℝ :=
  (coeff i j 0 : ℝ) / (5000*2^80) +
  (coeff i j 1 : ℝ) / (5000*2^40) * x + (coeff i j 2 : ℝ) / 5000 * x^2

theorem extra_eq (i j : Vertex) (h : i < j) (x : ℝ) :
    extra i j x = -((x - Centers.tau i j)^2) / 5000 :=
  let hh := coeff_spec i j h
  by norm_num [extra, Centers.tau, hh.1, hh.2.1, hh.2.2] <;> ring

end
end Thomson18.Queue
