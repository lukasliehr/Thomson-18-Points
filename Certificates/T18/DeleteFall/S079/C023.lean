import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 161983 through 162014 of forest segment 79 (4 roots,
walk cost 52). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S079.C023
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "b140c0769a0123d625258e824c0584a313d8a89dc443644090415430a122150540a00d7009a0007c01c12b8200ad3ade3110c86262a70600285a381dc4321e98a98b100c159a415030a122150540a00d7009a0003c11c12b820"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "7415431a122150540a00d7009a0007c11c12ba2084154312122150540a00d700df4007c01c11580884154312122150540a00d7009f0005c15d121a2084154312122150540a00d7009c0005c15d127a20"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S079.C023
