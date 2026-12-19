import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 233782 through 233843 of forest segment 114 (8 roots,
walk cost 131). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S114.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨8,hex% "849d4312120140540a00eaa842a368010b815508849d4312120140540a00eaa842a368000b815d08749d431a020140540a00eaa842a368013c000f88849d431a021140540a00eaa842a368012d000b88849d431a021140540a00eaa842a368002b8125088499411a021140560a00eaa842a36805a1002b8884994112020140560a40eaa842a36805aa81550084990112020140560a40eaa842a36805aa855500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S114.C006
