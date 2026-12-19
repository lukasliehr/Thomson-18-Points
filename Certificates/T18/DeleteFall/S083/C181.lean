import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 171396 through 171403 of forest segment 83 (6 roots,
walk cost 1126). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S083.C181
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "1cf219716c10a3a4231140c62a11581a8324ee13c8328492474695c30a221140500a00e8290aa354000b8025081c802ccd89e01789434948c5a4f1601c51c14d1048643d8887b695c10a220140500a00e8294aa25401a80017880000000000000000000000000000000000000000000000023fe695c10a220140500a00e8284aa25401a80017880000000000000000000000000000000000000000000000023fe695c10a220140100a00e8290aa35400ba0007881441350f826235818129cce4ad80714f1534411c10f21ab785d695410a220140500a00e8294aa35401a80017880000000000000000000000000000000000000000000000023fe695410a220140500a00e8294aa25401a80017881653a5b07c54c218610204e531606a229709e681ca120ef98d9695410a220140500a00e8284aa35401b800078808b6a0c018525531f181dc220ca179a074b84d44560533548d3695410a220140500a00e8284aa35401a80017880000000000000000000000000000000000000000000000023fe695410a220140500a00e8284aa35400b80007880000000000000000000000000000000000000000000000023fe695410a220140500a00e8284aa25401a80017880000000000000000000000000000000000000000000000017fe495c10a220140500a00e8294aa35401a80017880000000000000000000000000000000000000000000000023fe495c10a220140500a00e8284aa35401a8001788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8695c10a220140500a00e8294aa35401b0003f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "1695c10a220140500a00e8294aa35401bc000f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7695c10a220140500a00e8294aa35401b8001f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6695c10a220140500a00e8294aa35401ba001788"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7695c10a220140500a00e8294aa35401ba801588"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7695c30a221140500a00e8294aa354002b812508"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S083.C181
