import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 95301 through 95301 of forest segment 46 (1 roots,
walk cost 111). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S046.C116
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "2b199a78a209628827940e5a46069e064298e115e488546ca8711811a021100520a00a855c01274014a84aa800000000000000000000000000000000000000000000000023fe710c11a021100520a00a855c01274014a84aa800000000000000000000000000000000000000000000000023fe710c11a021100520840a855c01274004a94aa800000000000000000000000000000000000000000000000023fe511c11a021100520a00a855c01274014a84aa80043504f07c5cc6ac802a126531693a0cf089a0196117137299d511c11a021100520840a855c01274004a94aa80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6711c11a021100520a40a855c01274014a94aaa0"⟩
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
end Thomson18.Deletion.Images.Fall.S046.C116
