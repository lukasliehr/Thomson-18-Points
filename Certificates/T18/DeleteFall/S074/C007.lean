import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 151872 through 151890 of forest segment 74 (8 roots,
walk cost 1809). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S074.C007
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨16,hex% "4751221301637a1cc825a568ce50912f11a0b03911628920f961dc50a021140500a00d70105452a00ac000b880000000000000000000000000000000000000000000000023fe61dc40a021140500a00d70145442a80a4002b881237a1b1298478114b031c161de1688858b90a59a0900e101b361dc40a021140500a00d70105442a81a5002b800000000000000000000000000000000000000000000000023fe61dc40a021140500a00d70105442a81a4002b881ea0b08e435311400b198a741a2c538904ac020b4677944982161dc10a021140500a00d70145442a81a5002b800e68a48f741a8605602886a7a98b49ca0722301b4223135611761dc10a021140500a00d70145442a8125002b800055a1c130943812297b1a729c6d089e92380b8190a6455fc3961dc10a021140500a00d70145442a80a5002b880000000000000000000000000000000000000000000000023fe61dc10a021140500a00d70145442a80a5002b800000000000000000000000000000000000000000000000023fe61dc10a021140500a00d70145442a01a5002b800000000000000000000000000000000000000000000000023fe61dc10a021140500a00d70145442a00a5002b881ea0b08e435311400b198a741a2c538904ac020b467796a4d9861dc10a021140500a00d70045442a81a5002b800000000000000000000000000000000000000000000000023fe61dc10a021140500a00d70045442a80a5002b880000000000000000000000000000000000000000000000023fe61dc10a021140500200d70145442a80a5002b880000000000000000000000000000000000000000000000023fe61dc10a021100500a00d70145442a80a5002b880000000000000000000000000000000000000000000000017fe61d8502021140500a00d70105412a812b8154400000000000000000000000000000000000000000000000023fe6158502021140500a00d70105412a812b815440"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "661d8502021140520a00d70145452a81ab815440"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "861d8502021140500a00d70145452a81af815440861dc50a021140520a00d70145452a81a9000b88761dc50a021140520a00d70145452a81a1802a88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "661dc50a021140500a00d70145452a81a5802a88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "661dc50a021140500a00d70145452a81a5002b88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "761dc50a021140500a00d70145452a81a4002f88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "661dc50a021140500a00d70145452a81ad000b88"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S074.C007
