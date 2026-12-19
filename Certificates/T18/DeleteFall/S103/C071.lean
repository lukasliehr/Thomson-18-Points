import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 212627 through 212627 of forest segment 103 (1 roots,
walk cost 353). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S103.C071
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "17fe6984502020148500a40e8a8caa2d400558140880000000000000000000000000000000000000000000000023fe6984502020148440a40e8a88aa2d40055814088211688a74192e511637818184468784a74ad8a6988e0083053a4984502020148500a40e8a8caa2d40055814088"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "66994502120148540a40e8a8caa2d40055814088"⟩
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
end Thomson18.Deletion.Images.Fall.S103.C071
