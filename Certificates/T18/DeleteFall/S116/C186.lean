import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239242 through 239243 of forest segment 116 (2 roots,
walk cost 599). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C186
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "23fe69d410a021140540a00e8a8ca80d0002e1003880000000000000000000000000000000000000000000000017fe69d410a021140540a00e8a88aa0d2002e1003880000000000000000000000000000000000000000000000023fe69d410a021140540a00e8a88aa0d2002e0003880000000000000000000000000000000000000000000000023fe69d410a021140540a00e8a88aa0d0002e100388209581af438511b086504a74458a699e382c04094e9139c594569d410a021140540a00e2a8ca80d0002e1003880000000000000000000000000000000000000000000000023fe69d410a021140540a00e2a8ca8092002e10038820a19db15bc8e2a4c20202c6454868170309c53a5e408f0c85369d410a021140500a00e8a8caa0d2002e1003880000000000000000000000000000000000000000000000023fe69d410a021140500a00e8a8caa0d2002e0003880224b086381036aa2f72e05284833b8467a56c035108a8cec1a69d410a021140500a00e8a8caa0d0002e1007880000000000000000000000000000000000000000000000023fe69d410a021140500a00e8a8caa0d0002e100388000000000000000000000000000000000000000000000001ffe695410a021140540a00eaa8caa0d0002e1003880000000000000000000000000000000000000000000000017fe695410a021140540a00eaa8ca80d2002e10038816a4b80c69223809e1418e549cae5b23078c220290623679173695410a021140540a00eaa8ca80d0002e1003882237352c580a283ce13110a89ccf73160684a348a0822b99c8d695410a021140540a00eaa8ca8056000b900518211508cf3b50c4ac652040e84580520cf3a56d20cae1061694529d410a021140540a00e8a8ca80d2002e100388"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d410a021140540a00eaa8caa0d2002e100788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d410a021140540a00eaa8caa0d6000b900518"⟩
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
end Thomson18.Deletion.Images.Fall.S116.C186
