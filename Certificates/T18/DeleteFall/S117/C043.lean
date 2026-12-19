import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239738 through 239738 of forest segment 117 (1 roots,
walk cost 155). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S117.C043
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1cf12c235012881e266958429e11185cb4a0c41018f6a88003d69d4302120140140a00eaa8ca8007c05c014808022711af4c5071b00b328b05018f698825a5030b8f08959282669d4302120140100a00eaa8caa007c05c0148080000000000000000000000000000000000000000000000023fe69d4302120140100a00eaa84aa007c05c014808000000000000000000000000000000000000000000000001ffe69d4302120140100a00e2a8caa007c05c0148081cf12c235012881e266958429e11185cb4a0c41018f6aa0a0eb49d4302120140140a00eaa8ca8007c05c014808"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d4302120140540a00eaa8caa007c05c114808"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S117.C043
