import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 166121 through 166132 of forest segment 81 (8 roots,
walk cost 699). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S081.C061
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1bfe495c11a021140500a00e82942a37400ab818500000000000000000000000000000000000000000000000001bfe495c112021140520a00e82942a27001aa8268500a23448980de07058742daa72d270944060c8f8b5503201b46a491c11a021140520a00e82942a27001aa8228500822c5487a5c3681813acd0701693944d530617c51021811113491c10a021140520a00e82942a27001aa822850"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495c11a021140520a40e82942a27001aa826850"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "7495c11a021140500a00e82942a37420ab8185087495c11a021140520a40e82942a27401aa824850"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "7495c11a021140520a00e82942a32421ab84a8108495c112020140520a00e82942a37421ab8155007495c11a020140500a00e82942a37420ab819508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "7495c11a021140520a00e82942a27401ab8248507495c11a021140520a00e82942a27001ab826850"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S081.C061
