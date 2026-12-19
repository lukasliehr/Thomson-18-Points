import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 194086 through 194088 of forest segment 94 (3 roots,
walk cost 286). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S094.C078
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "12832c4428d477b60c70620094e3311c98c10f5b14d1033081e495410a221140540a00e8289a815610aa8101880e853c8208cc95ba0d61620095c620cef442291354c58181902491410a222140540a00e8289a005610aa8195800000000000000000000000000000000000000000000000023fe491410a222140540a00e8289a005610aa8194800af831631282e345043a5a033e080b9aa114678918b481549b2491410a220140540a00e8289a815600aa8195800af8290961c2e144041ada633e080ac4e6354089067497c8a81491410a220140540a00e8289a815600aa8194800000000000000000000000000000000000000000000000023fe491410a220140540a00e8289a815600aa819180"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "6495410a223140540a00e8289a815610aa8185887495410a223140560a00e8289a815610aa818188"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6495410a222140540a00e8289a815610aa819588"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S094.C078
