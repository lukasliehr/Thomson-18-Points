import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 154818 through 154821 of forest segment 75 (3 roots,
walk cost 202). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S075.C107
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "cc42811741ab394440a46f6280b4c10e13cf1310251b48450e41d4602022140540a00d70105436a002b8154080c542a2402c2c3a5d0689e3690251a14e33cf1830024ae180674154702022140540a00d70145436a002b8154080cc238505c54d2a0233a40f5300e44169118713bc8d284c3c4f4154502022140540a00d70145436a012b8155000000000000000000000000000000000000000000000000023fe4154502022140540a00d701454368012b8155000a643c0c5b54e49c820c071009c8531693bcd0894241b6375164154502022140540a00d70105436a012b8155000000000000000000000000000000000000000000000000023fe01d4602022140540a00d70145436a002b8154080000000000000000000000000000000000000000000000023fe0154502022140540a00d70145436a012b815500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "741d4702022140540a00d70145436a002b817508"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "741d4702022140540a00d70145436a012b815508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "841d4702022140560a00d70145436a012b815500"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S075.C107
