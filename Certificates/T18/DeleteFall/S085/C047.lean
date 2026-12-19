import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 175034 through 175075 of forest segment 85 (9 roots,
walk cost 583). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S085.C047
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "1bfe69d4102220140520a00a828caa0d0c155002a900ec6aa0e222265a4051844f4b40c7c0ee32a2822c61114341c169d4102220140520a00a828caa050c155002a90000000000000000000000000000000000000000000000001ffe69d4102220140420a00e8294aa0d0c155002a90000000000000000000000000000000000000000000000001ffe6954502220140520a00a828caa0d0c155002a900ec6aa0e222265a4051844f4b40c7c0ee32a2822c6111433dc16954502220140520a00a828caa050c155002a900000000000000000000000000000000000000000000000017fe49d4502220140520a00a828caa0d0c155002a900ec6aa0e222265a4051844f4b40c7c0ee32a2822c61114345c149d4502220140520a00a828caa050c155002a9004e33081481a389deb52205384b04b883588cf03511629b2cd449d4102220140520a00a828caa0d0c155002a90000000000000000000000000000000000000000000000001ffe29d4502220140420a00e8294aa0d0c155002a90000000000000000000000000000000000000000000000001ffe29d4102220140420a00e8294aa0d0c155002a90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "869d450a221140500a00e829caa0d0c105102a90869d450a220140500a00e829caa0548195100b90869d450a220140500a00e829caa0508195102b90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d450a220140500a00e829caa0d0c115102a90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "869d450a220140520a00e829caa0d0c115002a90869d450a220140500a00e829caa0d08115102b90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "869d4502220140520a00e829caa0d0c155002a90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "869d4502221140520a00e829caa0d48154000b90869d4502221140520a00e829c0a0d5c154045420"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S085.C047
