import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 236564 through 236564 of forest segment 115 (1 roots,
walk cost 131). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S115.C068
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "10f391915412e1b4061142b62a083340b4c5e4138e30946a07769dc10a020140500a00e2a84aa0dc000a101788000000000000000000000000000000000000000000000001bfe69dc108020140500a00e2a84aa0dc001a10178808530a2a1ac0c0b4ee7a209684643214c008af8456e3a4de02269dc102020140500a00e2a84aa0dc001a10178818b5190f741b12a423208074298b4c60f3340e38c822878a12069dc102020140500a00e2a84aa0dc001a0017880000000000000000000000000000000000000000000000023fe69dc102020140500a00e2a84aa0dc00181017881850b87182da4301e23a50a62cae4c54010467821a479bec95469dc102020140500a00e2a84aa0dc000a101788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769dc10a020140540a00eaa84aa0dc001a101788"⟩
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
end Thomson18.Deletion.Images.Fall.S115.C068
