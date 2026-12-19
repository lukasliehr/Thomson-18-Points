import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 190138 through 190138 of forest segment 92 (1 roots,
walk cost 52). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S092.C112
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "1ffe491410a221140540a00e8289a82c202a920a9901e1634d021d497444502c683322773c494014d22c2580cef08d491410a221140540200e8289a82c282ad00ab80201634cf21d497444502c683458773c494014d22c2580e705af491410a221140540200e8289a82c282ad00a9801ea588d122401741a51a18761a27285f05080d22c6e42632891491410a221140540200e8289a82c280ad20ab801ee5b0d1225416c0450206761a303b9e95080d22c2540fb89b6491410a221140540200e8289a82c280ad00ab801ea588d122401741a51a18761a27285f05080d22c6e4254f1bd491410a221140540200e8288a82c280ad20ab80000000000000000000000000000000000000000000000001bfe491410a221140500a00e8289a82c282ad00ab801c542411234e25bd8130d50600d1514e173d2382c482365fc8c491410a221140500a00e8289a82c282a920ab801242ad0e099476441013c6d3104c01dc98b50a7c023595f4dc2491410a221140500a00e8288a82c282a920ab80024280ef719681c5aa640493098b28d24021aa7c0e18bbac5b5491410a221140500200e8289a82c282ad00ab80024281064bd6e1c5aa61c503014828d245b44c7c0e18b80dda7491410a221140440200e8289a82c282ad00ab801452044e5b52c3450f38e003048c521714946783c4d703645be481410a221140540200e8289a82c282ad00ab80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8491410a221140540a00e8289a82c282ad20ab90"⟩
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
end Thomson18.Deletion.Images.Fall.S092.C112
