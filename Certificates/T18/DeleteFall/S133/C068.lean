import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 273623 through 273623 of forest segment 133 (1 roots,
walk cost 110). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S133.C068
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1271bd402090672db061621091c728ccd8a60812dea0314b84d4954302122150540a00caa09a8003c15c128060105624f07b56650482038710316253d27745a88142430d28c6b4954302122150140a00caa89a8007c15c0280601302a1a2184e48b9ea619603c0a668c248b9227a16c502c6db74954302122150140200c2a89a8007c15c028460"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "64954302122150540a00caa89a8007c15c128460"⟩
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
end Thomson18.Deletion.Images.Fall.S133.C068
