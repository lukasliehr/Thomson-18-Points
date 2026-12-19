import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 189201 through 189286 of forest segment 92 (10 roots,
walk cost 571). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S092.C100
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "23fe4954702220140540a00e8289e00b102152015901a5405f15b989310e01a850601aa8a56243ca7818617127992a4954702220140500a00e8289e00b502152015900000000000000000000000000000000000000000000000023fe4954702220140500a00e8289e00b102152015900000000000000000000000000000000000000000000000023fe4954702220140500a00e8289e0035021520159016728e11729a9610c00a04f6340b49e2a40a05799c1190ae2584954702220140500a00e8289c00b502152015900000000000000000000000000000000000000000000000023fe4954702200140500a00e8289e00b5021520159010b3022c3c02f2a4825386d6a902032033456f394244b86a4eb4954502320140500a40e8289a802ac14092a500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "84954702220140540a00e8289e80b5422520559084954702220140540a00e8289a80be82a5200b90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "14954702220140540a00e8289e00b54235205590"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨5,hex% "74954702320148540a40e8289880aac05422a52084954702320148540a40e8289a002ac14092b52064954702320148540a40e8289a802ac14092a52084954702320148540a40e8288a802ac14096a52084954702220140540a00e8289e00be8235200b90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "84954702320148540a40e8289e00aac20502342874954702320148540a40e8289c00aac054222528"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S092.C100
