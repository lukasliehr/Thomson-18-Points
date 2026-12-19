import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 321149 through 321174 of forest segment 156 (10 roots,
walk cost 523). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S156.C093
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "23fe491450a023100540a82a00e9e82d00003400e180000000000000000000000000000000000000000000000023fe491450a023100540282a00e9e82d0000f410c180000000000000000000000000000000000000000000000023fe491450a023100540282a00e9e82d00007400e180000000000000000000000000000000000000000000000023fe491450a00310054028aa00e9e82d40007410e08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8491450a122100540a8aa00ede82d4001f4118088491450a122100540a8aa00ede82d40117410a08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8491450a123100540a8aa00ede82d40007410e08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "4491450a023100540a8aa00ede82d40007410e18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨6,hex% "84910502022100560a8aa40ede8255055505025074910502023108540a8aa00ede82d505540107408481450a022108540a8aa40e5e82d504c031154074814502022108540a8aa40e5e82d504c031554084810502022108540a8aa40e5e82d504c03555407491450a023100540a8aa00ede82d4000f410c18"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S156.C093
