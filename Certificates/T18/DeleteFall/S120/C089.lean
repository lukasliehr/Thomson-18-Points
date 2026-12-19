import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 246577 through 246577 of forest segment 120 (1 roots,
walk cost 465). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S120.C089
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "23fe49d430a022140540a00e8a8da001c00079014181a863c232092771a2a59600285c78bc644c10612d8a683da0e449d430a022140540a00e8a89a801c000e9014181a863c232092771a2a59600285c78bc644c10612d8a683dd0e449d430a022140540a00e8a89a801c00079014180000000000000000000000000000000000000000000000023fe49d430a022140540a00e2a8da001c00079014180000000000000000000000000000000000000000000000023fe49d430a022140540200e8a89a801c00079014180000000000000000000000000000000000000000000000023fe49d430a022140500a00e8a8da001c0007901418060225a60944c52e0e8a1e7194246a0c77080c53e295c13697349d430a020140540a00e8a8da801c00079014180000000000000000000000000000000000000000000000023fe49d430a020040540a00e8a8da801c00079014180000000000000000000000000000000000000000000000023fe49d420a022140540a00e2a8da001c00079014180000000000000000000000000000000000000000000000023fe495430a022140540a00eaa8da001c00079014180000000000000000000000000000000000000000000000023fe495430a022140540a00caa8da001c00079014180000000000000000000000000000000000000000000000023fe09d430a022140540a00e8a8da001c0007901418"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "649d430a022140540a00eaa8da809c000f901418"⟩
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
end Thomson18.Deletion.Images.Fall.S120.C089
