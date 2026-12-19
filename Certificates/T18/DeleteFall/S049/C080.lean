import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 101443 through 101443 of forest segment 49 (1 roots,
walk cost 289). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S049.C080
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "13fe51183121201085008c0a8541552605d8504540022a385c278204695861a1698a56d39430009e43206c729e916851183121201085008c0a85415526059850454080000000000000000000000000000000000000000000000023fe51183121201085008c0a85405526059850454080000000000000000000000000000000000000000000000023fe0118312120108500ac0a8541553601d850454000000000000000000000000000000000000000000000000023fe0118312120108500ac0a8541553601985045408"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "55118312120108500ac0a8541553605da5045408"⟩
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
end Thomson18.Deletion.Images.Fall.S049.C080
