import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 95147 through 95152 of forest segment 46 (4 roots,
walk cost 345). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S046.C098
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "23fe711811a021100520a40a8559402a9002aa4aa000000000000000000000000000000000000000000000000017fe711811a021100520a40a854d412a9002aa4aa000000000000000000000000000000000000000000000000023fe711811a021100520840a8559412a9002aa4aa00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7711811a021108520a40a855d412ad002aa4a8107711811a021108520a40a855d0127500aaa15210"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6711811a021108520a40a855d412a9002aa4aa10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7711811a021108520a40a855d41270002aa17a10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S046.C098
