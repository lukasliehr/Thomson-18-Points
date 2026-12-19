import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 95208 through 95209 of forest segment 46 (2 roots,
walk cost 55). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S046.C107
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "2930d8a83a276a0a27900b4ac6a3b40c8190f289c4885468a8711811a021100520840a855d0122d40aa84a8000000000000000000000000000000000000000000000000023fe711810a021100520a40a854d0507540aa215080"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7711811a021100520a40a855d012ad40aaa4a8107711811a021100520a40a855d0527540aa215090"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S046.C107
