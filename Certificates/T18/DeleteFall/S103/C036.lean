import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 212360 through 212360 of forest segment 103 (1 roots,
walk cost 190). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S103.C036
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "971963208aa0c4f0435ec3102f101a880cae4ad8a3c49c86949d450a020140540a00e8a88aa340113a0017801236442a59200789c7419a5724e50bd6c88c8202a066a159c4a49d450a020140540a00e8a88aa340112a0017880000000000000000000000000000000000000000000000023fe49d450a020140540a00e0a88aa340112a0017880000000000000000000000000000000000000000000000023fe49d450a020140440a00e8a88aa340112a0017880000000000000000000000000000000000000000000000023fe09d450a020140540a00e8a88aa340113a0017800000000000000000000000000000000000000000000000023fe09d450a020140540a00e8a88aa340112a001788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "649d470a020140540a00e8a88aa340913a001788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S103.C036
