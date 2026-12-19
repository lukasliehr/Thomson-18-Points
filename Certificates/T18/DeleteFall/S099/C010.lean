import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 203480 through 203482 of forest segment 99 (3 roots,
walk cost 1093). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S099.C010
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "17fe691c11a020140500840e0a942a35025aa0115801a43404860e20705e54ad474b8a78ac411b00f2414d323324aa691c11a020140500840e0a842a65025aa0115800000000000000000000000000000000000000000000000017fe691c11a020100500a40e0a942a35025aa01158002d81122020ae33d713a98323cc8804a26a8674b80c8ac34991691c11a020100500a40e0a942a35025aa001580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7691c112020140500a40e0a942a75025aa815580"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6691c11a020140500a40e0a942a75025aa811580"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6695c11a021140520a00e0a942a75020aa018388"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S099.C010
