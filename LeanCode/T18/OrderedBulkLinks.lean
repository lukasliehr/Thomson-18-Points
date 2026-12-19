import T18.OrderedBulkBank
import T18.OrderedTinyCells
import T18.TritExtension

/-! Certified old or transferred trit prices for the single reserved block. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Block225
set_option Elab.async false
set_option maxRecDepth 52000
set_option maxHeartbeats 47000000

theorem oldLinks : Tiny.Extension.valid Tiny.Ordinary.bank costs links = true :=
  by decide +kernel

theorem certified : Tiny.Certified costs :=
  Tiny.Extension.certified (A := Tiny.Ordinary.bank) (B := costs) (links := links)
    Tiny.Ordinary.certified oldLinks

#print axioms certified
end Thomson18.Whole.Factor.Permute.Vector.Block225

