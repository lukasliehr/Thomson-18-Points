import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 101569 through 101569 of forest segment 49 (1 roots,
walk cost 455). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S049.C137
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "23fe511811a021100520ac0a85415534014e0016a080000000000000000000000000000000000000000000000023fe511011a021100520ac0a85415536044e0016a0010f52c270308d2b93119a0220606429cf2c5823a4606ad51547511011a021100520ac0a85415536014e0016a080b0734661300b229310a1e72402f729062880c89dab1a6ece6a511011a021100520ac0a85415536014e0016a000000000000000000000000000000000000000000000000023fe511011a021100520ac0a85405536014e0016a080000000000000000000000000000000000000000000000023fe511011a021100520a40a85415536054e0016a080000000000000000000000000000000000000000000000023fe511011a021100520a40a85415536044e0016a080000000000000000000000000000000000000000000000023fe511011a0211005208c0a85415536054e0016a080000000000000000000000000000000000000000000000023fe511011a0211005208c0a85415536044e0016a080000000000000000000000000000000000000000000000023fe411011a021100520ac0a85415536044e0016a08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "4511811a021108520ac0a85415536054e0017a08"⟩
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
end Thomson18.Deletion.Images.Fall.S049.C137
