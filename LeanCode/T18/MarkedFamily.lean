import T18.MarkedBoxRun
import T18.MarkedBoxLift
import CAPNumeral.Hex
import Mathlib.Tactic.Eval

/-! Independent compact product endpoints. Symmetric coefficient transport
only proposes two natural literals. The kernel verifies the exact polynomial
identity and changes of slot width for each endpoint. -/
namespace Thomson18.Marked.Box12.Family
open CAP CAP.Bernstein
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 1024

/-- Untrusted proposal for the narrow and wide mixed literals.
The index is based on an unordered triple of exponents. -/
def inflate (data : ℕ) : ℕ × ℕ := Id.run do
  let mut small : ℕ := 0
  let mut large : ℕ := 0
  let offset : ℕ := (1 <<< 599) - (1 <<< 232)
  let mask : ℕ := (1 <<< 236) - 1
  for kk in [:13] do
    for jj in [:13] do
      for ii in [:13] do
        let x := 12 - ii
        let y := 12 - jj
        let z := 12 - kk
        let i := max x (max y z)
        let k := min x (min y z)
        let j := x+y+z-i-k
        let ix := i*(i+1)*(i+2)/6+j*(j+1)/2+k
        let a := (data >>> (236*ix)) &&& mask
        small := (small <<< 320) + a
        large := (large <<< 1184) + (a+offset)
  return (small,large)

noncomputable section
theorem exact_mixed (r : Fin 19) {X d m : ℕ}
    (hd : 0 < d) (hx : dataOk Small.shape m = true)
    (hm : (Code.mixed (endpoint r)).agreesR Small.shape m d = true)
    (hw : X = Small.widened m) (x y z : ℝ) :
    Code.Mixed r x y z = pEval Cache.P X x y z / (d:ℝ) := by
  rw [Code.mixed_repr r hd hm,hw]
  apply congrArg (fun t : ℝ => t / (d:ℝ))
  rw [pEval,pEval,show Cache.P.n = 12 by rfl,show Small.shape.n = 12 by rfl]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j hj =>
    Finset.sum_congr rfl fun i hi => ?_
  rw [Small.widened_coef hx (digit_lt (Finset.mem_range.mp hi)
    (digit_lt (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)))]

abbrev Triple := Fin 9 × Fin 9 × Fin 9
abbrev Plans := List (Option Compact.Proposal)
def plan (l : Plans) (i j k : Fin 9) :=
  l.getD (i.val*(i.val+1)*(i.val+2)/6 + j.val*(j.val+1)/2 + k.val) none

def triples : List Triple :=
  [(0,0,0),(1,0,0),(1,1,0),(1,1,1),(2,0,0),(2,1,0),(2,1,1),(2,2,0),(2,2,1),(2,2,2),(3,0,0),(3,1,0),
   (3,1,1),(3,2,0),(3,2,1),(3,2,2),(3,3,0),(3,3,1),(3,3,2),(3,3,3),(4,0,0),(4,1,0),(4,1,1),(4,2,0),
   (4,2,1),(4,2,2),(4,3,0),(4,3,1),(4,3,2),(4,3,3),(4,4,0),(4,4,1),(4,4,2),(4,4,3),(4,4,4),(5,0,0),
   (5,1,0),(5,1,1),(5,2,0),(5,2,1),(5,2,2),(5,3,0),(5,3,1),(5,3,2),(5,3,3),(5,4,0),(5,4,1),(5,4,2),
   (5,4,3),(5,4,4),(5,5,0),(5,5,1),(5,5,2),(5,5,3),(5,5,4),(5,5,5),(6,0,0),(6,1,0),(6,1,1),(6,2,0),
   (6,2,1),(6,2,2),(6,3,0),(6,3,1),(6,3,2),(6,3,3),(6,4,0),(6,4,1),(6,4,2),(6,4,3),(6,4,4),(6,5,0),
   (6,5,1),(6,5,2),(6,5,3),(6,5,4),(6,5,5),(6,6,0),(6,6,1),(6,6,2),(6,6,3),(6,6,4),(6,6,5),(6,6,6),
   (7,0,0),(7,1,0),(7,1,1),(7,2,0),(7,2,1),(7,2,2),(7,3,0),(7,3,1),(7,3,2),(7,3,3),(7,4,0),(7,4,1),
   (7,4,2),(7,4,3),(7,4,4),(7,5,0),(7,5,1),(7,5,2),(7,5,3),(7,5,4),(7,5,5),(7,6,0),(7,6,1),(7,6,2),
   (7,6,3),(7,6,4),(7,6,5),(7,6,6),(7,7,0),(7,7,1),(7,7,2),(7,7,3),(7,7,4),(7,7,5),(7,7,6),(7,7,7),
   (8,0,0),(8,1,0),(8,1,1),(8,2,0),(8,2,1),(8,2,2),(8,3,0),(8,3,1),(8,3,2),(8,3,3),(8,4,0),(8,4,1),
   (8,4,2),(8,4,3),(8,4,4),(8,5,0),(8,5,1),(8,5,2),(8,5,3),(8,5,4),(8,5,5),(8,6,0),(8,6,1),(8,6,2),
   (8,6,3),(8,6,4),(8,6,5),(8,6,6),(8,7,0),(8,7,1),(8,7,2),(8,7,3),(8,7,4),(8,7,5),(8,7,6),(8,7,7),
   (8,8,0),(8,8,1),(8,8,2),(8,8,3),(8,8,4),(8,8,5),(8,8,6),(8,8,7),(8,8,8)]

def covered (i j k : Fin 9) := if k ≤ j ∧ j ≤ i then decide ((i,j,k) ∈ triples) else true

theorem allCovered : ∀ i j k : Fin 9, covered i j k = true := by decide +kernel

theorem listed {i j k : Fin 9} (hk : k ≤ j) (hj : j ≤ i) : (i,j,k) ∈ triples := by
  have h := allCovered i j k
  rw [covered,if_pos (And.intro hk hj)] at h
  exact of_decide_eq_true h

def test (D : Endpoint) (X d : ℕ) (p : Fin 9 → Patch) (l : Plans) (v : Triple) :=
  Run.check D X d (p v.1) (p v.2.1) (p v.2.2) (plan l v.1 v.2.1 v.2.2)

theorem step {f : Triple → Bool} {v : Triple} {l : List Triple}
    (h : f v = true) (ht : l.all f = true) : (v::l).all f = true :=
  by simp only [List.all_cons,h,ht,Bool.and_true]

theorem finish {r : Fin 19} {X d : ℕ} {p : Fin 9 → Patch} {g : Fin 9 → Patch.Tests}
    {m : Model} {l : Plans}
    (hd : 0 < d)
    (hM : ∀ u v w, Code.Mixed r u v w = pEval Cache.P X u v w / d)
    (h : Cover.grid p) (hp : ∀ i, Cache.patchOK (p i))
    (hm : m.test (endpoint r) = true)
    (ht : ∀ i, Patch.signs m (p i) (g i) = true)
    (ha : triples.all (test (endpoint r) X d p l) = true) : Cover.EndpointTest r :=
  Run.ordinary (c := plan l) hd hM h hp hm ht fun i j k hk hj =>
    List.all_eq_true.mp ha (i,j,k) (listed hk hj)

#print axioms finish
end
end Thomson18.Marked.Box12.Family
