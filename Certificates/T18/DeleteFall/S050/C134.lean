import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 104035 through 104035 of forest segment 50 (1 roots,
walk cost 564). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S050.C134
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "23fe7118112021108520ac0a054d542740114004a18123730a70a00d2455012de63102f438458a98069e035a61e4ef7110112021108520a40a854d452740116004a180000000000000000000000000000000000000000000000017fe5118112021108520ac0a854d542740116004a180000000000000000000000000000000000000000000000023fe5118112021108120ac0a854d542740116004a1810e1854c89e0278124698ab5a4f01b00d2c542091e87194dd505118102021108520ac0a854d542740116004a18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "67118112021108520ac0a854d552740116005a18"⟩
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
end Thomson18.Deletion.Images.Fall.S050.C134
