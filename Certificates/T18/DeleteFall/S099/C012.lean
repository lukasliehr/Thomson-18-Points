import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 203484 through 203486 of forest segment 99 (3 roots,
walk cost 427). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S099.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "13fe695c112020140500a00e0a942a35021aa0117800000000000000000000000000000000000000000000000013fe695c112020140500a00e0a902a35021aa011780000000000000000000000000000000000000000000000001ffe695c112020140500a00e0a842a75021aa0117800000000000000000000000000000000000000000000000017fe695c112020140500a00e0a842a65021aa011780000000000000000000000000000000000000000000000001ffe695c112020140500a00c0a942a75021aa011780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8695c11a020140500a00e0a942a75020aa019788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6695c11a020140500a00e0a942a75021aa011788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8695c112020148500a00e0a942a75021aa015780"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S099.C012
