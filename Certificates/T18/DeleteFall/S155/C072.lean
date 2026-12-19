import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 319358 through 319370 of forest segment 155 (7 roots,
walk cost 261). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S155.C072
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "17fe495430a022100540a8aa00e8a8352102a411508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "74954702022100540a8aa00e8a8352112a4155487495470a022100540a8aa00e8a8352112a4115488495470a022100540a8aa00e8a8352102a413548"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "84954702022100540a8aa00e8a8352102f41740884954702022100540a8aa00e8a8352102b4175087495470a022100540a8aa00e8a8352102b41350884954702022100540a8aa40e8a8352112a415540"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S155.C072
