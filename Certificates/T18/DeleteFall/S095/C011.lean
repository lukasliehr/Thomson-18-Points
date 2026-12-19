import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 194760 through 194768 of forest segment 95 (3 roots,
walk cost 184). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S095.C011
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "23fe495410a203140540a00e8289c0114012b80743012a2984f5ba0d884ec20d003a58a41170884ae78c4d302eb5be495410a201140540a00e8289c0116012b80743012a89d8e100ab810cf08d0d79c8c03510885c54984b1a856279495410a201140540a00e8289c0116012b8074200000000000000000000000000000000000000000000000023fe495410a201140540a00e8289c0116012b805430"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6495410a223140560a00e8289c011601ab807430"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "7495410a223140540a00e8289c011601af8074306495410a223140540a00e8289a011601af80b430"⟩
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
end Thomson18.Deletion.Images.Fall.S095.C011
