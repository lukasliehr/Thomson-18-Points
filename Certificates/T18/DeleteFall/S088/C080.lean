import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 182146 through 182178 of forest segment 88 (15 roots,
walk cost 1300). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S088.C080
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "1bfe495c30a021140540a00e8284aa274202c000f881493b1d05bc4818486034b10314d13971821e4094e930c3d081495c30a021140540a00e8284aa270202c000f881cd0282f81e2659444624684ad9180cee10148310256bd5cc3d495c30a021140540200e8284aa274202c000f8808a620c01852572db079e22090672bcd04b84d445605303acb3495c30a021140540200e8284aa270202c000f880000000000000000000000000000000000000000000000023fe495c30a021140540200e82842a270202c000f8818d1060e3c4c92a80b2206f5340c844864096938c2f717e145f495430a020140540a00e8284aa374002f81340012a0bd9172e05410e01984d625cb0355089ca24186179130937495430a020140540a00e8284aa374002781340020931ca31110a7adcc885a01c4e5090c8825cf6a98b1017382e495430a020140540a00e8284aa370202f8134000000000000000000000000000000000000000000000000023fe495430a020140540a00e8284a8370202f813400000000000000000000000000000000000000000000000001ffe495430a020140500a00e8284aa374002f8134000000000000000000000000000000000000000000000000023fe495430a020140500a00e8284aa370202f8134000c17a900208a75b9916a603205e6194ee135114ac0a8326e0484954302020140540a00e8284aa370200f817408"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495c302020140540a00e8284aa374212a815588"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8495c30a021140540a00e8284aa374202b8125087495c302020140540a40e8284aa374212a815580"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7495c30a020140540a00e8284aa374202b813508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "8495c30a021140560a00e8284aa320212b84a8508495c30a021140560a00e8284aa324212b84a810"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "6495c30a020140540a00e8284aa374202f813408"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7495c302020140540a00e8284aa374202f817408"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7495c30a021140540a00e8284aa324212f84a810"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "7495c30a021140540a00e8284aa320212f84a850"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "7495c30a021140540a00e8284aa374212c000f888495c30a021140540a00e8284aa374212d000b88"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨3,hex% "8495c30a020140540a00e8284aa374213d000b888495c30a020140540a00e8284aa320213f84a8507495c30a020140540a00e8284aa324213f84a810"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append (single data9 hit9))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 15 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S088.C080
