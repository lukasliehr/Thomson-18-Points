import T18.GraphBoundsMixed
import T18.LabelledDirected
import CAP.Wsos.CertKernel

/-! Count all ordered triples and the contributions incident to each of
the 153 pairs using the exact classes of N18-mixed. The first four labels
are the marked ones and (0,1), (2,3) are the diagonals. -/
noncomputable section
namespace Thomson18.Crossing.Price
open scoped RealInnerProductSpace
open CAP.Wsos CAP.ThreePoint Finset


inductive Kind where
  | side | diagonal | inter | ordinary
  deriving DecidableEq, BEq

inductive Tri where
  | SSD | SXX | DXX | XXY | YYY
  deriving DecidableEq, BEq

def marked (i : Label) := Nat.blt i.val 4

def kind (i j : Label) :=
  if marked i then
    if marked j then
      if i.val / 2 == j.val / 2 then Kind.diagonal else .side
    else .inter
  else if marked j then .inter else .ordinary

def typ (i j k : Label) :=
  if marked i && marked j && marked k then Tri.SSD
  else if kind i j == .side || kind i k == .side || kind j k == .side then .SXX
  else if kind i j == .diagonal || kind i k == .diagonal || kind j k == .diagonal then .DXX
  else if marked i || marked j || marked k then .XXY
  else .YYY

/-- Dyadic numerators of the triple constants in cross/N18-mixed.json. -/
def cost : Tri → ℕ
  | .SSD => 2006866732421
  | .SXX => 19659561751862
  | .DXX => 12827455407247
  | .XXY => 34069268011670
  | .YYY => 54759963151055

def mult : Kind → Tri → ℕ
  | .side, .SSD => 2
  | .side, .SXX => 14
  | .diagonal, .SSD => 2
  | .diagonal, .DXX => 14
  | .inter, .SXX => 2
  | .inter, .DXX => 1
  | .inter, .XXY => 13
  | .ordinary, .XXY => 4
  | .ordinary, .YYY => 12
  | _, _ => 0

def tally (f : Label → ℕ) : ℕ := sumN (fun i => f (Queue.vertex i)) 18

private theorem sum_range_eq (f : ℕ → ℕ) : ∀ n, sumN f n = ∑ x ∈ range n, f x
  | 0 => (sum_range_zero _).symm
  | n+1 => (congrArg (· + f n) (sum_range_eq f n)).trans (sum_range_succ _ _).symm

theorem tally_eq (f : Label → ℕ) : tally f = ∑ i, f i :=
  calc
    _ = ∑ i ∈ range 18, f (Queue.vertex i) := sum_range_eq _ _
    _ = ∑ i : Fin 18, f (Queue.vertex i.val) :=
      (Fin.sum_univ_eq_sum_range (fun i => f (Queue.vertex i)) 18).symm
    _ = _ := sum_congr rfl fun i _ => by simp [Queue.vertex, Nat.mod_eq_of_lt i.isLt]

def count (i j : Label) (t : Tri) : ℕ :=
  tally fun k => if i ≠ k ∧ j ≠ k ∧ typ i j k = t then 1 else 0

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem count_check (t : Tri) : ∀ i j : Label, i ≠ j → count i j t = mult (kind i j) t := by
  cases t <;> decide +kernel

def tripleCost (i j k : Label) : ℝ := (cost (typ i j k) : ℝ)/2^48
def scaled : ℕ := tally fun i => tally fun j => tally fun k =>
  if Distinct3 i j k then cost (typ i j k) else 0

theorem scaled_check : scaled = 6 * (4 * cost .SSD + 56 * cost .SXX +
    28 * cost .DXX + 364 * cost .XXY + 364 * cost .YYY) := by decide +kernel

theorem sum_cost : dsum3 tripleCost / 6 = 33801971819668772 / 2^48 :=
  have he : dsum3 tripleCost = (scaled : ℝ)/2^48 := by
    simp only [scaled,tally_eq,dsum3,sum3,tripleCost,Nat.cast_sum,Nat.cast_ite,
      Nat.cast_zero,sum_div,ite_div,zero_div]
  by rw [he,scaled_check]; norm_num [cost]

end Thomson18.Crossing.Price

