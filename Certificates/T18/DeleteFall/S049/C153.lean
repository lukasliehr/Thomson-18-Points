import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 102254 through 102326 of forest segment 49 (5 roots,
walk cost 717). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S049.C153
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "23fe7198112021108520a40a0545552740106005818000000000000000000000000000000000000000000000001ffe7198102021108520a40a8545552740154004a180000000000000000000000000000000000000000000000023fe7198102021108520a40a8545552740154000a180000000000000000000000000000000000000000000000023fe7198102021108520a40a85455527400560048180000000000000000000000000000000000000000000000017fe7118112021108520a40a8545552740116004a18123730a70a00d2455012de63102f438458a98069e035a5f18ef7118102021108520a40a8545552740116004a180000000000000000000000000000000000000000000000017fe3198102021108520ac0a8545552740154004a180000000000000000000000000000000000000000000000017fe3198102021108520ac0a8545552740056004818"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "87198112021108520ac0a8545552700116007a18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "67198112021108520ac0a854555274011e005818"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "67198112021108520ac0a8545552740116005a18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "67198112021108520ac0a8545552740156004a18"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "8719811a021108520ac0a85455522504a8115210"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S049.C153
