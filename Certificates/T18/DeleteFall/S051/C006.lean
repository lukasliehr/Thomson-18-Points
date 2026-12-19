import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 104496 through 104496 of forest segment 51 (1 roots,
walk cost 57). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S051.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1bfe5118312120108500ac0a854c8549084aa24b5000e58112b7b10d1380688c2a1bd66429806a624838470975dc365118312120108500ac0a854c8549084aa04b50016f324082b88d1b15138a012060a41a257306f5a4e2034ee8451118312120108500ac0a854c8549084aa24b5001a1609e380225719272290b4ada78bc022848640d8e82b9a4fc1118312120108500ac0a854c8549084aa04b500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "75118312120108500ac0a854c8549084aa24f510"⟩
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
end Thomson18.Deletion.Images.Fall.S051.C006
