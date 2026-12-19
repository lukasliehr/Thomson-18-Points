import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 294468 through 294474 of forest segment 143 (3 roots,
walk cost 523). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S143.C063
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "1bfe491411a021150540a00d3a0b4a1050258502b80000000000000000000000000000000000000000000000001bfe491411a021150540a00d3a0b481050258502ba0000000000000000000000000000000000000000000000001bfe491411a021150540a00d3a0b481050258102ba00a98046c6acca711003bc5103c475b14881469899a171241c73491411a021150540a00d380b481050258502ba01000c47071da22a48a6196f7300b48c2434542395a87c231573491411a021150540a00d380b481050258500ba0000000000000000000000000000000000000000000000001bfe491410a023150540a00d3a0b4a1050258102b80029431c201caf51a0d592230950d2386783d464880c8ac3fc4f491410a023150540a00d3a0b4810502585027800a83a9841852672db178a00204672b4ce4c1e88b1625007f081491410a023150540a00d3a0b4810502585023a0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7491411a023150540a00d3e0b481050218502fa0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7491411a023150540a00d3a0b481050258502fa0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7491411a023150540a00d3a0b4a1050258502ba0"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S143.C063
