import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 157704 through 157773 of forest segment 77 (15 roots,
walk cost 369). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S077.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨9,hex% "861d8302020140560a00d70155412a812b815540861dc30a020140540a00d70155412a802b813508861dc30a021140540a00d70155412a802b812508861dc10a020140540a00d70155412a81bc000f88861dc10a020140540a00d70155412a81b4002f88861dc10a021140540a00d70155412a81ac000f88861dc10a021140540a00d70155412a81a4002f88861dc10a021140540a00d70155412a81a5002b88861d8102020140560a40d70155412a81aa815540"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "861dc30a021140540a00d70155412a812d000b88861dc302020140540a00d70155412a802f817408761dc30a020140540a00d70155412a802f813408"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "761dc30a021140540a00d70155412a812c000f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "861dc30a020140540a00d70155412a813d000b88761dc30a021140540a00d70155412a812e000788"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 15 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S077.C000
