import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 170908 through 170947 of forest segment 83 (12 roots,
walk cost 1282). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S083.C167
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨16,hex% "12a0b99182de5410e01984d62d2e0355089ca2418617909fc39495c30a020140500a00e8294aa374000b8035080ac140f15b5464850023c6e6384054169395a888c2f312ebc64495c30a020140500a00e8294aa274200b8035080e27152008cc863571829e420c2f31ca26a229701505b25ecda495c30a020140500a00e8294aa270200b80350810e0a9917b60649c821940b625705340e3c4c81146478756472495c30a020140500a00e82942a374002b8135000000000000000000000000000000000000000000000000013fe495c30a020140500a00e82942a374000b81350812a0b99182de5410e01984d62d2e0355089ca241861792eace3495c30a020140500a00e82942a374000b8035081300b4b17adca410e01984c641697014889ca269861790a3039495c30a020140500a00e82942a370200b81350812459c23401c56a99079a2209069395e68adc2441806aab89fd495c30a020140500a00e82942a354000b8035080000000000000000000000000000000000000000000000023fe495c30a020140500a00e829428374000b8035080cc23d516adc53850012470601c95c14d114f143c23313cb4fa495c30a020140500a00e8284aa374000b803508085789c60b40c1ad3152207205ed520c32880c844ee5a548469495c30a020140500a00e8284aa370202b8115080c14b882381a5629f15a203204ae49c66789714340c82b09074495c30a020140500a00e8284aa370200b8135080000000000000000000000000000000000000000000000023fe495c30a020140500a00e82842a374000b8035080000000000000000000000000000000000000000000000023fe495430a020140500a00e8284aa370202b811508000000000000000000000000000000000000000000000001ffe495430a020140500a00e8284aa370200b8135081500342f72229608a3598874c18b71c7142802284866bfb693d095c30a020140500a00e82942a370200b813508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8495c302020140500a40e8294aa374212a8155808495c30a020140500a40e8294aa374212a8115808495c302020140500a00e8294aa374212a815588"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495c30a021140500a00e8294aa374202b812508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6495c30a020140500a00e8294aa374202b813508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8495c302020140500a00e8294aa374202f817408"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7495c30a021140500a00e8294aa324212f84a810"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "7495c30a020140500a00e8294aa324213f84a8107495c30a021140500a00e8294aa374212d000b888495c30a021140500a00e8294aa270012f826850"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7495c30a020140500a00e8294aa374213d000b88"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "7495c30a020140500a00e8294aa3742138001f88"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S083.C167
