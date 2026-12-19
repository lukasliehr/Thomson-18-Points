import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 169846 through 169976 of forest segment 82 (35 roots,
walk cost 2194). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S082.C051
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "10f0c4cd63a07489401ac857260a62c453c50d004667912098e695c30a020140500a00e0284aa654200b80350818d11c65311cb7c50a8052030ce984504095cb629af1020585e695c10a020140500a00e0284aa74421b5002b80000000000000000000000000000000000000000000000001ffe695c10a020140500a00e0284aa74420b5002b8818d11c65311cb7a9118052020ce984506095cb629af1020685e695c10a020140500a00e0284aa71421b5002b8010f23407309c38a58a8156138e09714243458b13d0a034dc075695c10a020140500a00e0284aa65421b5002b80000000000000000000000000000000000000000000000001ffe695c10a020140500a00e0284aa6542195002b88000000000000000000000000000000000000000000000001ffe695c10a020140500a00e0284aa6542135002b88000000000000000000000000000000000000000000000001bfe695c10a020140500a00e0284aa65420b5002b8816570a2c3402f0286921d0d6a90f032262044b80cae49fbf0ae695c10a020140500a00e0284aa64421b5002b800e2691c60bc101a169532250a14d788a321a2c038f05a49916a695c10a020140500a00e0284aa61421b5002b800000000000000000000000000000000000000000000000013fe695c10a020140500a00e0284aa55421b5002b80000000000000000000000000000000000000000000000001ffe695c10a020140500a00e0284aa5542195002b880ab1b406385848a9c9821e238c25726062096c8a1e053765596695c10a020140500a00e0284aa5542135002b80000000000000000000000000000000000000000000000001ffe695c10a020140500a00e0284aa55420b5002b88000000000000000000000000000000000000000000000001ffe295c10a020140500a00e0294aa74421b5002b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8695c10a021140500a00e0294aa75421ad000b888695c10a021140500a00e0294aa75421a4002f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8695c10a021140500a00e0294aa75421ac000f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8695c10a020140500a00e0294aa75421b5002b88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8695c10a020140500a00e0294aa75421b4002f88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "8695c10a020140500a00e0294aa75421ba0017888695c10a020140500a00e0294aa75421b8001f888695c10a020140500a00e0294aa75421bc000f88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7695c30a021140500a00e0294aa754202a812588"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7695c30a020140500a00e0294aa754202a813588"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "8695c30a020140500a00e0294aa754212a811588"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨3,hex% "8695c30a021140500a00e0294aa754202b8125088695c302020140500a40e0294aa754212a8155807695c302020140500a00e0294aa754212a815588"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨2,hex% "8695c302020140500a00e0294aa754202b8175086695c30a020140500a00e0294aa754202b813508"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨3,hex% "8695c302020140500a00e0294aa754202f8174088695c30a020140500a00e0294aa754202f8134088695c302020140500a00e0294aa754212b815508"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨4,hex% "8695c30a020140500a00e0294aa754213d000b888695c30a020140500a00e0294aa700213f84a8508695c30a021140500a00e0294aa754212d000b888695c30a021140500a00e0294aa700212f84a850"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨2,hex% "8695c30a020140500a00e0294aa754213a0017888695c30a020140500a00e0294aa754213c000f88"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "8695c30a020140500a00e0294aa754213a801588"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨7,hex% "7695c302120148500a00e0294aa700215784a8508695c302120140500a00e0294aa754215a8015888695c30a120140500a00e0294aa754211a8015888695c30a120140500a00e0294aa700211f84a8508695c302020140500a00e0294aa754217c000f888695c302020140500a00e0294aa7542178001f888695c302020140500a00e0294aa754217a001788"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨2,hex% "8695c302120148500a40e0294aa700215584a8508695c302120148500a00e0294aa7542152801588"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append (single data15 hit15))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 35 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S082.C051
