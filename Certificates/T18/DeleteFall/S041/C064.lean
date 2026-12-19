import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 85469 through 85473 of forest segment 41 (2 roots,
walk cost 183). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S041.C064
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "251a2d71de18152442c6c69d2b6004f28d4e31030444ff114519050a021100520a40a855055368054a04a8081a65206703c8e2c1710a58221948884af139903a5a01afbfc73119050a021100520a40a855455368254a04a8080000000000000000000000000000000000000000000000023fe119050a021100520a40a855455268254a04a808"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7519450a021100520a40a85545536824ea014288"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6519450a021108520a40a855455368254a04a808"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S041.C064
