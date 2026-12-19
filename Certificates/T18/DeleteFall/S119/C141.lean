import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 245129 through 245134 of forest segment 119 (3 roots,
walk cost 189). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C141
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "17fe69d430a020140540a00eaa8ca801d013010079008b2bce0185265320d8a1c2195c121a07489a87c5605329c43469d430a020140540a00e8a8ca801d01301007900452450a58e00605a733dc97244129d6c0348383d5132053c1969d4302022140540a00e208ca801dc17000aa400000000000000000000000000000000000000000000000017fe695430a022140540a00eaa8ca801d013010079008b2bce0185265320d8a1c2195c121a07489a87c5605320dc6a695430a022040540a00eaa8ca801d01301017801c349d716bd0a11025030d060151589a87a5c121a0728d60064695430a020140540a00eaa8ca801d01301007900ef4348208cc972a2b8158028e077048643e291354c5815f04129d430a020140540a00eaa8ca801d01301007900e94018e33c301446b5148d3214c0348383e2b104a74ba5ec2c295430a022140540a00eaa8ca801d0130100790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d430a022140540a00eaa8ca801f0130100790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "869d4302022140540a00ea08ca801fc17010aa40669d430a022140540a00eaa8ca801d0130101790"⟩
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
end Thomson18.Deletion.Images.Fall.S119.C141
