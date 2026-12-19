import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 194747 through 194751 of forest segment 95 (3 roots,
walk cost 461). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S095.C007
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "17fe4954102223140540a40e8289a0116012a80b4300c2836290a9eb730a301c886bd277190a600512849058d4a8774954102222140560200e8289e811601aa8155000000000000000000000000000000000000000000000000023fe4954102222140520a40e8289e811601a28055000000000000000000000000000000000000000000000000023fe4954102222140520a00e8289e811601a28155000000000000000000000000000000000000000000000000023fe4954102222140520a00e8289e811601a2815100"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74954102222140560a40e8289e811611aa815500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "6495410a223140560a40e8289c011601aa8074308495410a223140560a40e8289a011601aa80b430"⟩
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
end Thomson18.Deletion.Images.Fall.S095.C007
