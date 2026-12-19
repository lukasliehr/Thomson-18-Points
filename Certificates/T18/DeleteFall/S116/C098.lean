import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 238679 through 238679 of forest segment 116 (1 roots,
walk cost 61). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C098
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1c650d3123d67621a1014506015129d2f6991012dc120d9e08e689410a021140540a00ea28ca82c280a840ab801c652d3123c071a181134b060151115cf699100ace32265d5bd689410a021140540200ea288aa2c280a840ab801af50cd121d6863a01014496160689d2f0214d12dc120ca759f689410a021140540200e228caa2c280a840ab800272add06bd4861809110710314d59dc9222067882389680da0689410a021140440a00ea28ca82c280a840ab800000000000000000000000000000000000000000000000023fe289410a021140540a00ea28ca82c280a840ab80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6699410a021140540a00ea28caa2c280a840ab90"⟩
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
end Thomson18.Deletion.Images.Fall.S116.C098
