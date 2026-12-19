import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 299829 through 299829 of forest segment 146 (1 roots,
walk cost 34). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S146.C023
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "10709051719a9514035bd906004b484674460a3388d7945bd9f495410a022050540a00d3c027811f000c20078810709051719a9514035bd906004b484674460a3388d7945d59f495410a022050540a00d3c017811f000c200788045204ed60d51725067ae004046762c49315a483d51702249b4495410a022050140a00d3c037811f000e000788045204ed60d51725067ae004046762c49315a483d51702245b4495410a022050140a00d3c027811f000e200788045204ed60d51725067ae004046762c49315a483d51702251b4495410a022050140a00d3c017811f000e2007881070904f719a9514035c5901018b484674460a3388d7948fd9f495410a022040540a00d3c037811f000e000788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8495410a022150540a00d3c037811f200e200788"⟩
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
end Thomson18.Deletion.Images.Fall.S146.C023
