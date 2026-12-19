import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 174014 through 174016 of forest segment 84 (3 roots,
walk cost 867). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S084.C050
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "1bfe695410a021140500a00e829ca835421ac000b8812361e2f4404a0acc4034ae6a98013cc88adc50920938dbc46b695410a021140500a00e829ca835421a80007880e223cad71901802234ad4c29dcb600411a62a6bc9041b39849695410a021140500a00e829ca815421ac000b8812361e2f4404a0acc4034ae6a98013cc88adc50920938f61557695410a021140500a00e829ca815421a800078815129c0940e047adcc684c2824e5190d162dc17a140136a5481695410a021140500a00e829ca815421a4002f800000000000000000000000000000000000000000000000023fe695410a021140500a00c829ca815421a80007880000000000000000000000000000000000000000000000023fe691410a021140500a00e829ca815421a80007881c7591507c50d1b0061142953171419ed02604138e3097efd91295410a021140500a00e829ca815421ac000b880000000000000000000000000000000000000000000000023fe295410a021140500a00e829ca815421a8000788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7695410a021140500a00e829caa35421a4002f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7695410a021140500a00e829caa35421ad000b88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7695410a021140500a00e829caa35421ac000f88"⟩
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
end Thomson18.Deletion.Images.Fall.S084.C050
