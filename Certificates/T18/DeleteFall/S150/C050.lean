import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 309171 through 309216 of forest segment 150 (6 roots,
walk cost 52). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S150.C050
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "849d450a02110050088a800fd0a500e1af445420849d450a02110050088a800f50a500e1af44d420849d450a02110052088a800fd0a500e1ab4454208499450a02110050088a800fdaa500e5ac000f488499450a02110050088a800fdaa500e5a8010f488499450a12110050088a800fdaa500e5a8010f40"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S150.C050
