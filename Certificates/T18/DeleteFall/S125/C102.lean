import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 257847 through 257911 of forest segment 125 (11 roots,
walk cost 346). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S125.C102
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "7695c302020140540a00f8084aa015c17514aa408695c202020140540a00fa284aa015c17511a8408695c30a020140540a00faa84aa0148135100b90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨7,hex% "8695c302020140540a00faa84aa017c0341170088695c30a021140540a00fa084aa017c12410aa407695c30a021140540a00f8284aa017c12414a8408695c30a021140540a00faa84aa007c1241028188695c30a020140540a00faa84aa017c1241114088695c302021140560a00f8284aa095c15404a8407695c302020140540a00f8084aa095c15514aa40"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6695c302020140540a00faa84aa017c134115008"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S125.C102
