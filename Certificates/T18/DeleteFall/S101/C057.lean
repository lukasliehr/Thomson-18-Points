import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 207165 through 207184 of forest segment 101 (7 roots,
walk cost 708). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S101.C057
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1c349e2d43c90028450accc6a151600467adc12260519c2b4c168d450a021140500a00e8a980a05704542003900000000000000000000000000000000000000000000000023fe68d450a021140500a00e8a8c0a0570454200390100209c609d515c1af614694188d28ce90454c13c2e5c3e79c049d450a021140500a00e8a8c0a05704542003900070c5a32091033d6e53125720c4688a30a60702d8a7c6f0a6c49d450a021140500a00e8a8c020570454200390000000000000000000000000000000000000000000000001bfe499450a021140520a00e8a9c020d54454200528"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "869d450a021140520a40e8a9c020d54454040528769d450a021140520a40e8a9c0a0d54454040428769d450a021140520a40e8a9c020d54454200528"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869d450a021140500a00e8a9caa09601a0100f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d450a021140500a00e8a9c0a0d20454202f90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "569d450a021140500a00e8a9c0a0d70454200790"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769d450a021140500a00e8a9c020d7c055244028"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S101.C057
