import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 151631 through 151858 of forest segment 74 (37 roots,
walk cost 2592). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S074.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨19,hex% "22c338705bced0a0091148a8b14e441602192f105a339678c4c61dc71a021140500a00d70105440a802d000b880000000000000000000000000000000000000000000000023fe61dc712021140500a00d70105440a802d000b880000000000000000000000000000000000000000000000023fe61dc61a021140500a00d70105440a802d000b88000000000000000000000000000000000000000000000001bfe61dc51a021140500a00d70105440a812d000b880015a5c428cc2622276c1ea2882d19de0718895b1488446818a61dc51a021140500a00d70105440a808d000b881e3585c95120088987419a53a62d095eb60c8202a067202508361d8502021140520a40d30145442a812a80d44000e3406d3c42f2a4824296c539106002230d6f395a44c46a8c161d8502021140520a40d30105442a812a80d4400000000000000000000000000000000000000000000000017fe61d8502021140520a40d30105412a812a80d44002b1c4ea23c10131062b5c97214111a0c015a41ade78a7568a661d8502021140520a40d30045442a812a80d4400000000000000000000000000000000000000000000000023fe61d8502021140520a00d30145442a812a80d44002c538105c4cd2a0823a46f5300e4416f11869394248b49254761d8502021140520a00d30105442a812a81d4401e3585c95120088987419a53a62d095eb60c8202a06721ced8c61d8502021140520840d30145442a812a80d4400000000000000000000000000000000000000000000000023fe61d8502021140520840d30105442a812a80d4400000000000000000000000000000000000000000000000023fe61d8502021140500a40d30145442a812a80d4401c3505a9811e088967419853ad31684af60c8202a06721cf98c61d8502021140420a40d30145442a812a80d4400000000000000000000000000000000000000000000000023fe61d8502021140420a40d30105442a812a80d4400000000000000000000000000000000000000000000000013fe61d8502021100520a40d30145442a812a80d4400000000000000000000000000000000000000000000000023fe61d8502021100520a40d30105442a812a80d4400000000000000000000000000000000000000000000000017fe61d8102021140520a40d30145442a812a81d440"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "861dc512020148500a40d70145450a81aa015580861d8512020148500a40d70145450a81aa0155c0861d8512020148520a40d70145450a81aa015540"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "861dc51a021140500a00d70145450a81aa010788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "561d8512021140520a40d30145450a81aa81d440"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "761d8512020140520a40d70145450a81aa815540"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "861dc51a020140500a40d70145450a81aa811580861d8512020140500a40d70145450a81aa8155c0"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "861dc51a021140520a00d70145450a81a1802a88861dc51a020140500a00d70145450a81aa811588"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "761dc51a021140500a00d70145450a81a5802a88"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "561dc51a021140500a00d70145450a81a5002b88"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "661dc51a021140500a00d70145450a81ad000b88"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨4,hex% "861dc71a020140500a00d70145450a812a811588861dc71a021140500a00d70145450a802a812588861dc51a020140500a00d70145450a81b4002f88861dc51a021140500a00d70145450a81ae000788"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨2,hex% "861d8712020140520a00d70145450a812b815540861d8712020140520a40d70145450a812a815540"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨2,hex% "861dc71a020140500a00d70145450a813d000b88761dc71a021140500a00d70145450a812d000b88"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨7,hex% "8415470a121140500a00d70145452a86e0110f808415450a021140500a00d70145452a86e011af807415450a021140520a00d70145452a86e011ab8084158702120148500a40d70145452a86e00155c08415c70a121140500a00d70145452a86e0010f808415c50a021140520a00d70145452a86e001ab80861d8712120148500a00d70145450a8102c055c8"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨4,hex% "761d8502020148520a40d70145452a81aa015540861d8502021148520a40d70145452a81aa015440861d8502021148520a40d30145452a81aa01d44084150702120148500a40d70145452a86e01155c0"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨1,hex% "761d8502020148500a40d70145452a81aa0155c0"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨3,hex% "761dc50a021140500a00d70145452a81aa010788861dc50a020148500a00d70145452a81aa011780861dc50a020148500a40d70145452a81aa011580"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨1,hex% "661d8502021140520a40d30145452a81aa81d440"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append (single data16 hit16)))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 37 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S074.C002
