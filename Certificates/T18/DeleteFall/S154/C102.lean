import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 317092 through 317106 of forest segment 154 (5 roots,
walk cost 202). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S154.C102
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1600b04851c66215af74229088832ba2b0314831d2d7c10305c49d430a020100540a8aa00e9a801520345285200000000000000000000000000000000000000000000000023fe49d430a020100540a8aa00e9a801520345205200000000000000000000000000000000000000000000000023fe49d410a020100540a8aa00a9a801521315285200000000000000000000000000000000000000000000000023fe495450a020100540a8aa00a9a801521354285200a7434430a4ca72e2c7920028467710c853e098898d5801a4e6495450a020100540a8aa00a9a801521315285200000000000000000000000000000000000000000000000023fe495450a020100540a8aa00a9a80152125528520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "849d4702020100540a8aa00e8a80152175568520749d470a020100540a8aa00e9a00152135529520649d470a020100540a8aa00e9a80152135528520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "849d4702020100540a8aa00edaa0952115515008749d4702020100540a8aa00edaa0152170101558"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S154.C102
