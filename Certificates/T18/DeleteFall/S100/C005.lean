import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 204953 through 204953 of forest segment 100 (1 roots,
walk cost 165). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C005
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "23fe4914102120148500a00e8a14aa37025a80057800000000000000000000000000000000000000000000000013fe490c102120148500a00e8a14aa37025a80057800000000000000000000000000000000000000000000000023fe490c102120148100a00c8a94aa37025a80057800000000000000000000000000000000000000000000000023fe4904102120148500a00e8a14aa37025a80057800000000000000000000000000000000000000000000000023fe090c102120148500a00e8a14aa37025a8005780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6491c102120148500a00e8a94aa37025a8015780"⟩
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
end Thomson18.Deletion.Images.Fall.S100.C005
