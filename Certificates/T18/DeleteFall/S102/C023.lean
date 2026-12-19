import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 210328 through 210340 of forest segment 102 (3 roots,
walk cost 266). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S102.C023
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "1bfe499410a021140560a00a8a80a8360948180aa8806c0c40d23a0f408c53a92b7250a6400209c6522e267b523dc1491450a021140560a00a8a80a8360948180aa880000000000000000000000000000000000000000000000023fe491450a021140560a00a8a80a8360948180aa800000000000000000000000000000000000000000000000023fe491450a021140560a00a8a80a83609481808a880000000000000000000000000000000000000000000000023fe491450a021140560a00a8a80a83609481802a880000000000000000000000000000000000000000000000023fe491450a021140560a00a8a80a8160948180aa881ca21c102b12f32d0d08e220b111228d0495c75bc401b53cdbc489450a021140560a00a8a80a8360948180aa880000000000000000000000000000000000000000000000023fe4110508021140560a40e8a80aa36015aa055020"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8499450a021140560a00e8a80aa36095a1802a8874990508021140560a40e8a80aa36095aa855020"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "5499450a021140560a00e8a80aa360958180aa88"⟩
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
end Thomson18.Deletion.Images.Fall.S102.C023
