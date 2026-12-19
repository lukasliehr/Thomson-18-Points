import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 197519 through 197550 of forest segment 96 (6 roots,
walk cost 481). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S096.C067
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1bfe4910112023140560a00e828dd02c0c55400aa900000000000000000000000000000000000000000000000013fe4910112023140560a00e828dd02c0c55400aa80070405696a9c4780c2894ec1c0e9581aa63c2512224719d998e4910112023140560a00a828dd02c0c55400aa800000000000000000000000000000000000000000000000017fe4910112023140540a00e828dd02c0c55400aa800513a88130183825e86adc581ca11a44e311eb0351162ad7d0b4910112021140560a00e828dd02c0c55400aa80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "74910112023140560a00e8289d02d5c55402586084910112023140560a00e8289c02d5c5540278608481411a023140560a00e8285f0ac0c4c030aa90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74910112023140560a00e828df0ac0c55400aa90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "8491411a023140560a00e8288902d5c4a82258608491411a023140540a00e828df0ac0c10510aa90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S096.C067
