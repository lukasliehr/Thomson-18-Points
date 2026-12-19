import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 215637 through 215638 of forest segment 105 (2 roots,
walk cost 331). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S105.C101
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "17fe49d470a020140540a00e8a89a0087c2052014280000000000000000000000000000000000000000000000023fe49d470a020140540a00e8a89a0087c2042014280000000000000000000000000000000000000000000000017fe49d470a020140500a00e8a89a0087c2852014280000000000000000000000000000000000000000000000023fe49d430a020140540a00e8a89a0087c2052014280000000000000000000000000000000000000000000000017fe495470a020140540a00e8a89a0087c2852014280000000000000000000000000000000000000000000000023fe495470a020140500a00e8a89a0087c2852014280000000000000000000000000000000000000000000000017fe495450a120140540a00e8a89a0087c2852014281664b04428d4879e0d70620094e323a297a0d05b14d10065954495450a120140540a00e8a89a0083c285201428"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "649d470a120140540a00e8a89a008fc285201428"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "649d470a120140540a00e8a89a008fc285009428"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S105.C101
