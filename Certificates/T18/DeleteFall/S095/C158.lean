import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 196355 through 196355 of forest segment 95 (1 roots,
walk cost 340). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S095.C158
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "ca73465090e943d9058a20090cf7147041d31629a25839780b495411a223140540a00e8289a005c10aa810588000000000000000000000000000000000000000000000001bfe495411a221140540a00e8289a015410aa8105880000000000000000000000000000000000000000000000017fe495410a223140540a00e8289a015c10aa810588000000000000000000000000000000000000000000000001bfe495410a223140540a00e8289a015c10aa01058820b081b17b127118655208e645606aa0348906204a77b94b82c495410a222140540a00e8289a015c10aa810588209081d163d672a0825186d6454d02d2381902394247bae290e495410a222140540a00e8289a015c10aa010588"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495411a223140540a00e8289a015c10aa818588"⟩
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
end Thomson18.Deletion.Images.Fall.S095.C158
