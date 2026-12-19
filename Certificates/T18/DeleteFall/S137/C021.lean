import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 282368 through 282371 of forest segment 137 (3 roots,
walk cost 93). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S137.C021
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "23fe495431a022150540a00d2a08a481c000b9005180e86a9e3110c92b97160600205a678cae442293a98b103d2110495431a022150540a00d2a08a481a000b9005180e132960111056b1d08a5e319025399ae1262f4280b831ee598495431a022050540a00d2a08a481e000b900518"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "5495431a022150540a00d2a8ca489e000b9005188495431a022150540a00d028ca489f04a84007908495431a022150540a00d028ca489c04a8401f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S137.C021
