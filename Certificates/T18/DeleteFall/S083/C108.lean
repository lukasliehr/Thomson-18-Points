import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 170587 through 170587 of forest segment 83 (1 roots,
walk cost 317). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S083.C108
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1bfe695c302020140420a00e8294aa354212a80550006e585103340c13cb13a889230d0521e20346b28627726d5a7b6954302020140520a40a8284aa354202a8055000000000000000000000000000000000000000000000000013fe6954302020140520a00e8284aa354212a8055000000000000000000000000000000000000000000000000023fe6954302020140520a00e8284aa254212a805500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "1695c302020140520a40e8294aa354212a815500"⟩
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
end Thomson18.Deletion.Images.Fall.S083.C108
