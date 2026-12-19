import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 315981 through 315991 of forest segment 154 (8 roots,
walk cost 606). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S154.C027
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1c6441a559e21781231114c4b8f1681612bd506088341a2341169d4702120100540a88200e8aa0a5002ac0571006f385302a08e0444c6acca33208190406a9e15a62571f1984c69d0702120100540a88200e8aa0a5002ac057101e44354562603881c1118eb3a62572c0d53c2264103218d796069d0702120100540a88200e8aa0a5002ac057000000000000000000000000000000000000000000000000023fe69d0702120100540a88200e8aa0a5000ac057100000000000000000000000000000000000000000000000023fe69d0702120100540a88200e8aa0a5000ac0570016e601501446d23ca732029530d043e2d0088329d2b0bbee08569d0702100100540a88a00e8aa0a5212a805540"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "869d4702100100540a88a00ecaa0ad212a801550769d4702100100540a88a00ecaa0a5212a805550"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "869d4702120100540a88200ecaa0a5a02ac05510869d4702100100540a88a00ecaa0af012a800750769d4702100100540a88a00ecaa0ad012a801750"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d4702120100540a88200ecaa0a5202ac05550"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d4702120100540a88200ecaa0a5002ac05750"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "869d4702120100540a88200ecaa0ad202ac01550"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S154.C027
