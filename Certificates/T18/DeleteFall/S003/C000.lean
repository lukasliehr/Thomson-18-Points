import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 6855 through 7608 of forest segment 3 (4 roots,
walk cost 101). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S003.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "14f60d20709a58122b09d0629e0b4bc9168440419ca1b20748f5190702320108400a40ac0541526a245504a148"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "85190702320108400a40ac0541536aa45505a148859d0502220100420a40ac0541536aa1aa855500879d4502220100400a00ac0541532aa9aa815540879d4702220100400a00ac0541532aa92a815540"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S003.C000
