import T18.PermVectorSound
import T18.VectorJobs.VP00
import T18.VectorJobs.VP01
import T18.VectorJobs.VP02

/-! Three compact template banks and their separately routed exclusions. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector
open FamilyArithmetic
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 28000

theorem from_data {B V : ℕ → ℕ} {w L base t : ℕ} (hw : Nat.blt w (1 <<< 6048) = true)
    (he : Kron.encoded w (Kron.expand w) = true) (hv : valid B w = true)
    (ht : t = tr w) (hr : rounded B V L = true)
    (hf : base = FactorReplay.sum (floorPrice L)) : BankOK B V w L base t :=
  ⟨(Nat.blt_eq.mp hw).trans_eq (show 1 <<< 6048 = capacity 5 by decide +kernel),he,hv,ht,hr,hf⟩

theorem certP00 : BankOK P00.B P00.V P00.w P00.L P00.base P00.t :=
  from_data P00.narrow P00.encoded P00.priced P00.matched P00.costed P00.sum_eq

theorem checkP00 : Done (tickets VP00.block VP00.xs) :=
  done_all (b := VP00.block) (xs := VP00.xs) certP00 VP00.accepted

theorem certP01 : BankOK P01.B P01.V P01.w P01.L P01.base P01.t :=
  from_data P01.narrow P01.encoded P01.priced P01.matched P01.costed P01.sum_eq

theorem checkP01 : Done (tickets VP01.block VP01.xs) :=
  done_all (b := VP01.block) (xs := VP01.xs) certP01 VP01.accepted

theorem certP02 : BankOK P02.B P02.V P02.w P02.L P02.base P02.t :=
  from_data P02.narrow P02.encoded P02.priced P02.matched P02.costed P02.sum_eq

theorem checkP02 : Done (tickets VP02.block VP02.xs) :=
  done_all (b := VP02.block) (xs := VP02.xs) certP02 VP02.accepted

def initial := tickets VP00.block VP00.xs ++
  (tickets VP01.block VP01.xs ++ tickets VP02.block VP02.xs)

theorem first : Done initial :=
  together checkP00 (together checkP01 checkP02)

theorem count : initial.length = 698 := by decide +kernel

#print axioms first
#print axioms count
end Thomson18.Whole.Factor.Permute.Vector
