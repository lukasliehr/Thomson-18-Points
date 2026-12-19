import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 203521 through 203521 of forest segment 99 (1 roots,
walk cost 547). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S099.C031
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "17fe695c31a020140500a00e0a942a350203d000b880000000000000000000000000000000000000000000000023fe695c31a020140500a00e0a902a3502035000b880000000000000000000000000000000000000000000000023fe695c31a020140500a00e0a842a3502035000b880000000000000000000000000000000000000000000000017fe295c31a020140500a00e0a942a750203d000b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6695c31a020140500a00e0a942a750213d000b88"⟩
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
end Thomson18.Deletion.Images.Fall.S099.C031
