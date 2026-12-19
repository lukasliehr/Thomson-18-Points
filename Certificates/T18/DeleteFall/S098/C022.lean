import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 201330 through 201338 of forest segment 98 (2 roots,
walk cost 147). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S098.C022
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1e15a4f0298686b98a1101103226395e4721aa5892380642d9e49d440a023100560800a8a9007a6a00a1802a8816101d864a20e7b46a29051024e8336245a9cc188a183c2a1a149d440a023100560000e8a9007a6a00a1802a880000000000000000000000000000000000000000000000023fe49d410a023100560800a8a9007a6a00a1802a880000000000000000000000000000000000000000000000023fe49d410a023100560000e8a9007a6a00a1802a88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "549d450a023100560800e8a9007b6a01a1802a88649d4502022100560840e8a9007b6a01aa815500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S098.C022
