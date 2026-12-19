import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 330683 through 330684 of forest segment 161 (2 roots,
walk cost 83). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S161.C021
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "1bfe7198102121148520a0aa95454126a012c00a01818b6850048e24815e651dc249ca17c6035b44432140732874197198102121148520a0aa15454126a012c00a0181702242e3b4d12bc0a60868440cc50e24701693bc22696a08317198102121148520a0aa15454126a012800a41806a115cc7c52b410e08182d50d6d0311049ca271a2f0924b8103198102121148520a0aa95554126a012c00a0180c1629c440ce06962b13e092844d3bc8e02d3133143820290133198102121148520a0aa95554126a012800a41822b80d0038585691ca325e28bc253a60413563419c0530ac85a3198102121148520a0aa95554126a012800841818b6850048e24815e651dc249ca17c6035b444321407313f8603198102121148520a0aa95550126a012c00a018000000000000000000000000000000000000000000000001bfe3198102121148520a0aa95550126a012800a41810e21ccc541312b4237880b428703300b4c5cd3bc82285acc683198002121148520a0aa95554126a012800a4180000000000000000000000000000000000000000000000023fe3198002121148520a0aa95554126a012800a408"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "77198102121148520a0aa95554126801bc00901877198102121148520a0aa95554126a012c00a418"⟩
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
end Thomson18.Deletion.Images.Fall.S161.C021
