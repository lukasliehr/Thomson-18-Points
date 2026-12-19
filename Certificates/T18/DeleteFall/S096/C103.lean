import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 198634 through 198636 of forest segment 96 (2 roots,
walk cost 487). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S096.C103
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "17fe69dc702120100500800e8a9007c2a805e000788000000000000000000000000000000000000000000000001bfe69dc702120100500800e8a1007c2a815e0007801e8534ce89e014944402c6c5a62c7004f3c14d3102540c2fc2469dc702120100500800e8a1007c2a805e0007880000000000000000000000000000000000000000000000023fe69dc702120100500800e8a1007c2a805e000780048890a350121819ed3b1cb79ca12080b4c0666b9914288197f69dc702120100500800e8a1007c2a805c0007880000000000000000000000000000000000000000000000023fe69dc702120100500800e8a1007c2a005c0007881e15358e81d064944402c7102e2c7344f3a5483102580c3341a69dc702120100500800e0a9007c2a815e0007801e95b4f163a08508a0184866262a72de7821a028466112c1c2d69dc702120100500800e0a9007c2a815600078804181163481053b0d16bdca23c41199a05a4e543991828c913069dc702120100500800e0a1007c2a805e000788004419811146b4c1517b5c721861135053bc0e5412b6457e42e69dc702120100500800c8a9007c2a805e0007880000000000000000000000000000000000000000000000023fe69dc702120100400800e8a1007c2a805e000788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769dc702120100500800e8a9007d2a815e000788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869dc702120108500800e8a9007d2a8007815608"⟩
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
end Thomson18.Deletion.Images.Fall.S096.C103
