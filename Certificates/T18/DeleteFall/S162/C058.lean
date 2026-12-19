import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 333270 through 333270 of forest segment 162 (1 roots,
walk cost 165). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S162.C058
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1bfe7198702120148500a8aa1549a808281a0108438000000000000000000000000000000000000000000000001bfe7198702120148420a8aa1549a800281a01084381491418719566885af021c43b8812b531809885016f30e504337198602120148520a8aa1549a808280a010843818e6ac0829c901bc5132541220d07c5c1131435a4e50360ec3d7198602120148520a8aa1549a800281a01084381c744541491e08096d1998571d31204ad5be02028666232104c7198602120148500a8aa1549a808281a0108438164531c348102695f009e26090ad3ba2f5a440341881a81659d7198602120148500a0a89549a808281a01084380000000000000000000000000000000000000000000000023fe7198602120148420a8aa1549a808280a0108438"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77198702120148520a8aa9549a808281a0108438"⟩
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
end Thomson18.Deletion.Images.Fall.S162.C058
