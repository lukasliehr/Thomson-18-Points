import T18.D5Blocks
import T18.DirectJobs.B002K0X0000
import T18.DirectJobs.B001K1X0000

/-! Two complete tag-10 blocks, with no partial coverage assumption. -/
noncomputable section
namespace Thomson18.Whole.Factor.Direct.Small
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 28000

theorem b2 : Checked B002K0X0000.b :=
  finish B002K0X0000.checked (by decide +kernel)

theorem b1 : Checked B001K1X0000.b :=
  finish B001K1X0000.checked (by decide +kernel)

def blocks := [B002K0X0000.b,B001K1X0000.b]
theorem checked : CheckedAll blocks := join (one b2) (one b1)
theorem count : B002K0X0000.xs.length + B001K1X0000.xs.length = 208 := by decide +kernel

#print axioms b2
#print axioms b1
#print axioms checked
#print axioms count
end Thomson18.Whole.Factor.Direct.Small
