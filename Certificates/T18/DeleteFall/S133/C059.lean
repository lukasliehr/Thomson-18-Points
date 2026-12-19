import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 273571 through 273584 of forest segment 133 (4 roots,
walk cost 336). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S133.C059
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "1ffe4954202022150540a00ca28da80be01a8400f80000000000000000000000000000000000000000000000001ffe4954202022150540a00ca28da80be01a0400f80000000000000000000000000000000000000000000000001ffe4954202022150540a00ca28ca88be01a8400f80000000000000000000000000000000000000000000000001ffe4954202022150540a00ca289a88be01a8400f800000000000000000000000000000000000000000000000017fe4954202022150540a00ca209a88be01a8400f80000000000000000000000000000000000000000000000001ffe4954202022150540a00ca08da80be01a8400f8000931c8b1046f8c1c8515ac3990508183811cf1352b5442a4884954202022150540a00ca089a88be01a8400f80000000000000000000000000000000000000000000000001ffe4954202022150540200ca289a88be01a8400f800000000000000000000000000000000000000000000000017fe4954202022150140a00ca28da80be01a8400f800000000000000000000000000000000000000000000000017fe4954202022150140a00ca289a88be01a8400f800ec025af438261146b245501018a6c08172e2830ca74be0e43d4954202020150540a00ca28da80be01a8400f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "84954202022150540a00ca28da88be01a8400f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "74954302022150540a00caa88a80b40684605f9084954302022150540a00caa88a80b50684605790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "84954302022150540a00caa88a80bd0684601790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S133.C059
