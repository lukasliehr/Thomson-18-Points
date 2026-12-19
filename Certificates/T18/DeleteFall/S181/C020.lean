import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 371490 through 371517 of forest segment 181 (6 roots,
walk cost 1111). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S181.C020
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1bfe695c10a029140400e01e9515540d0802b002118110138813980f1a58a5b6250c10e114643456a034ef6250a85e695c10a028140400601e951c540d2802b0021180000000000000000000000000000000000000000000000023fe695c10a028140400601e9518540d2802b0021181f07088131ca86a58a88d601c22f394243214b4b44e6010a85e695c10a028100400e01e95195409a802b0021180000000000000000000000000000000000000000000000023fe695c10a028100400e01e951954092802b002118"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7695c10a028140400e01e951d540d28114102b10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8695c10a029140400e01e951d5409281a0102b10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6695c10a029140400a01e951c140d6800b94a820"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "8695c10a029140400e01e951d540d2002b0025187695c10a029140400e01e951d540d2802b002118"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "6695c10a028140400e01e951d540da802b002118"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S181.C020
