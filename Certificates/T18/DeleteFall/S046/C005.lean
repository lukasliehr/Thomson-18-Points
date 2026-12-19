import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 94223 through 94224 of forest segment 46 (2 roots,
walk cost 588). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S046.C005
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1bfe7118312120108520a40a855d0123a00aaa02510000000000000000000000000000000000000000000000001bfe7118312120108520a00a855d0123a00aaa12510000000000000000000000000000000000000000000000001bfe3118312120108500a40a855d0123a00aaa12510"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77118312120108520a40a855d0126800aaa1b510"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "77118312120108520a40a855d0127a00aaa12510"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S046.C005
