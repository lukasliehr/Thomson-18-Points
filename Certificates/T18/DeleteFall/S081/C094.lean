import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 166239 through 166361 of forest segment 81 (10 roots,
walk cost 447). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S081.C094
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1bfe495c310120140500a40e82942a270005582685000c238307a22268caa499674b16e3c0241a8022bcc86c68a53d495c310120140500a40e82942a2700055806850000000000000000000000000000000000000000000000001ffe495c310020148500a40e82942a27000558268500000000000000000000000000000000000000000000000017fe495c310020148500a40e82942a2700055806850"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8495c312120148500a00e82942a37421428055887495c312120148500a00e82942a37421438055086495c312120148500a00e82942a2700157826850"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8495c312120148500a40e82942a27001558268507495c312120148500a40e82942a324215584a810"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "8491411a021148520a40e82942a27405aa02585074914112120148500a00e82942a37c25a801578074914112120148500a40e82942a37c25a80155807495c312120148500a40e82942a2740155824850"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8491411a021140520a40e82942a27805aa823850"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S081.C094
