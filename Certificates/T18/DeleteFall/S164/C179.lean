import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 337809 through 337810 of forest segment 164 (2 roots,
walk cost 114). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S164.C179
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "4309d06c4ab08ce96290f5300d58d02204af4c0ce3c6660087190502121148520a82b8049e022aa03c0030281438a5c16958058a0821de67942d5a4f17104050e066212bc457190502121148520a82b8049e022a803c00302812a208ae6456f1a0078182d50d0c02d30898826bcee0953f84a7190502121148520a82b0049e022aa03c00302812a308ab6c5d040ce07902c520695819089caf688ce092660083190502101148520a8ab8049e022aa13c0030280e62096f644ae0a0096a870501881ada221a304bc2e3953f84a3190502101148520a8ab8049e022aa1380030281078a580695c178a0a30d64794e95b42474603500464312bc453190502101148520a8ab8049e0228a13c003028"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "67190502121148520a8ab8049e022aa13c00302887190502121148520a8ab8049e022aa12c201428"⟩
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
end Thomson18.Deletion.Images.Fall.S164.C179
