import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 313656 through 313788 of forest segment 153 (18 roots,
walk cost 1520). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S153.C014
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "1ac429d003c62584862a4f10314d8c0ee13c241952832ffa489495c70a020100540a82a00e4aa270011c000f4814b3c403789c56a586091107016939611305e44098a1b6b59bc495c70a020100540a82a00e42a270011c000f480000000000000000000000000000000000000000000000023fe495c50a021100540a82a00e4aa27000ac000e480000000000000000000000000000000000000000000000023fe495c50a021100540a82a00e0aa37000ac000e480000000000000000000000000000000000000000000000023fe495c50a021100540a82a00e0aa27000ac000e48000000000000000000000000000000000000000000000001bfe4954702120108540a8aa00e4aa3701052401548000000000000000000000000000000000000000000000001bfe4954702120108540a8aa00e42a3701052401548000000000000000000000000000000000000000000000001bfe4954702120108540a8aa00e42a3701052001548000000000000000000000000000000000000000000000001bfe4954302120108540a8aa00e4aa370105240154800261869220af0c0f172daa219030bc40628ae4adb03c5b641b4954302120108540a8aa00e4aa3700052401548003618892a02f140f172daa219030bc40628ae5b6074c5ebc344954302120108540a8aa00e42a37010524015481e90a9cd5a227818821940c49e2d6016e8290611464787aa1864954300120108540a8aa00e4aa3700052401548"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "84954702120108540a88200e4aa3701157402ac074954702120108540a8aa00e4aa3701017415208"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74954702120108540a8aa00e4aa3701152401548"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "8495c50a021100540a8aa00e4aa37001ad000b488495c50a021100540a8aa00e4aa37001a5002b488495c50a021100540a8aa00e4aa37000ab418508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6495c50a021100540a8aa00e4aa37001ac000f48"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7495c70a020100540a8aa00e4aa370013c000f48"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "8495c702120100540a8aa00e4aa370000f415c087495c70a120100540a8aa00e4aa370000f411c088495c70a020100540a8aa00e4aa370013e000748"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7495c70a120100540a8aa00e4aa370011a001748"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "7495c70a120100540a8aa00e4aa370011e000748"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨4,hex% "8495c702120108540a8aa00e4aa37001524015488495c702120108540a8aa00e4aa37000074156088495c702120100540a8aa00e4aa370015e0007487495c702120100540a8aa00e4aa370015a001748"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "7491c102120108540a8aa00e4aa37045a8015740"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append (single data9 hit9))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 18 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S153.C014
