import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 310104 through 310105 of forest segment 151 (2 roots,
walk cost 218). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S151.C097
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "c22a5d17b50c3ac23228106016d520c2724f178c90287f086749d4702020100500a82a00f50a0b404d4205e400000000000000000000000000000000000000000000000023fe49d4702020100500a82a00f50a0b404d4005e4014d4988058d828a207785c539461825717988e035481306615949d4702020100500a82a00f40a0b404d4205e400000000000000000000000000000000000000000000000023fe49d4602020100500a8aa00f50a0b404d4005e400000000000000000000000000000000000000000000000023fe4954702020100500a82a00f50a0b404d4005e40"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d4702020100500a8aa00f50a0b404d4205f50"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "649d4702020100500a8aa00f50a0bd24d4201550"⟩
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
end Thomson18.Deletion.Images.Fall.S151.C097
