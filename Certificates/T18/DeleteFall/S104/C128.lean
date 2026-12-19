import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 214490 through 214491 of forest segment 104 (2 roots,
walk cost 33). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C128
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "ac0b86a591e080a27321a929d2e0c16c008838a9a67a1a2c604990502020140520a40e8a8caa0d50555010290222219681b00f6a9c72a430881053a9a61308e1bd700a421c924990502020140460a40e8a89aa0d50555010290"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "84990502020140560a40e8a8daa2d5055501029084890502020148560a40e8a85aa0d5055505c030"⟩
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
end Thomson18.Deletion.Images.Fall.S104.C128
