import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 229940 through 229940 of forest segment 112 (1 roots,
walk cost 219). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C121
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "17fe69d0202020140500a00ea298aa0b501a840578003140e0629c8b0304e6bd2a83444199000bd4c5a5c589e0095269d0202020140500a00ea218aa0b501a84057801635380c69624825e2404e649cae5b22f30c2052204137348ec69d0202020140500a00ca298aa0b501a84057800000000000000000000000000000000000000000000000023fe69d0202020140400a00ea218aa0b501a84057801c2228ed8a203781260acac5a4f16004e2a9a40bd1019b8be1569d0202020140100a00ca298aa0b501a8405780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d4202020140500a00ea29caa0b501a8405790"⟩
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
end Thomson18.Deletion.Images.Fall.S112.C121
