import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 394652 through 394797 of forest segment 192 (7 roots,
walk cost 128). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S192.C020
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨7,hex% "84158302028150500d702950dd00b4420a205f107415c202028150500d702950d940bc01a8201f108411c30a029150500d502950dd009785a0820a2084158302028150500d702950dd00178174920a207415c10a029150500d702950c900d7820a24a8207615c202008150500d702950d14015817511a83086118102028150500d702950d54095815591a090"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S192.C020
