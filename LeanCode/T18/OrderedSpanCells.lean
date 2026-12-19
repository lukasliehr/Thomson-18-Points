import T18.OrderedSpanBank
import T18.OrderedTinyCells
import T18.TritExtension

/-! The slot checks prove either an exact copy or full-interval transport
from the certified ordinary table. No polynomial is trusted on a new interval. -/
noncomputable section
namespace Thomson18.Tiny.SpanSample
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 40000000

theorem transfer : Extension.valid Ordinary.bank table links = true := by decide +kernel

theorem certified : Certified table :=
  Extension.certified (A := Ordinary.bank) (B := table) (links := links)
    Ordinary.certified transfer

#print axioms transfer
#print axioms certified
end Thomson18.Tiny.SpanSample

