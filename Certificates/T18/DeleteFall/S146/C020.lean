import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 299823 through 299826 of forest segment 146 (2 roots,
walk cost 47). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S146.C020
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "22709050419a9514035b98f8b0024846742e0a3388d796f3888495410a022050540a00d3c033811e200f800c2822709050419a9514035b98f8b0024846742e0a3388d796f3088495410a022050540a00d3c027811f000f800c2822709050419a9514035b98f8b0024846742e0a3388d796f3488495410a022050540a00d3c027811e200f800c28222684e070d45226065b10f8940b78869305a441d50731a99b6495410a022050540a00d3c027811e000f800c2822709050419a9514035b98f8b0024846742e0a3388d796f4488495410a022050540a00d3c017811f000f800c2822709050419a9514035b98f8b0024846742e0a3388d796f4888495410a022050540a00d3c017811e200f800c28226731483bd2122c051b4508814f138cd4b17021c61416059ae495410a022050540a00d3c017811e000f800c282212140f339305a86261da88a18a08ce64804b73ca4834439a7495410a022050140a00d3c027811f000f800c282212140f339305a86261da88a18a08ce64804b73ca4834441a7495410a022050140a00d3c017811f000f800c28"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8495410a022150540a00d3c037811f200f800c288495410a022150540a00d3c036011f203e200788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S146.C020
