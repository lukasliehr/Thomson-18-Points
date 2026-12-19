import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 101154 through 101154 of forest segment 49 (1 roots,
walk cost 95). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S049.C037
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "17fe791c112120108500ac0a854155240585504a8002074a9ae8bd0c32ca0184445c54c6a0ce7a607280611104b090791c112120108500a40a854155340585504a8001ed88cc5740eb40082605497aa2b80d0101d2d615c41194a5c5791c112120108500a40a854155340485504a8000000000000000000000000000000000000000000000000023fe791c112120108500a40a854155140585504a8000e3805af145c9019682a88c53d89680a2412261860b71f609c4791c1121201085008c0a854155240585504a8001c27a1700458619cad0912a531f1225a00b8c8288f01ae05dba791c1121201085008c0a054155340585504a800000000000000000000000000000000000000000000000001bfe791c102120108500ac0a854155340585504a8001c27a1700458619cad0912a531f1225a00b8c8288f01ae049ba791c1021201085008c0a854155340585504a8000000000000000000000000000000000000000000000000023fe790c112120108500a40a854155340585504a800"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7791c112120108500ac0a854155340595505a800"⟩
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
end Thomson18.Deletion.Images.Fall.S049.C037
