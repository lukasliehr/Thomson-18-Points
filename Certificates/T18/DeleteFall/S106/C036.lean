import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 217607 through 217608 of forest segment 106 (2 roots,
walk cost 222). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S106.C036
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "17fe498450a023140540a00e8a81a82d205c0200b900000000000000000000000000000000000000000000000017fe498450a023140540200e8a81a82d605c0200f80000000000000000000000000000000000000000000000001ffe498450a023140540200e8a81a82d205c0202f801a62c00f73083889013a92b3b98b8a802094707a506237391ba498450a023140540200e8a81a825605c0200f801a62a1ec5b883888e14aa00385aa8b1621b8b07a506202dadb3498450a023140540200e0a81a82d605c0200f800000000000000000000000000000000000000000000000023fe498450a023140540200e0a81a825605c0200f8014609c7088082695095b98f5b00238471215d0325a87ab979c2498450a023140500a00e8a81a82d205c0200b900232ad288994e6340f112075848831dc96b00a78a0389500da6498440a023140540200e8a81a82d205c0202f800000000000000000000000000000000000000000000000023fe498440a023140540200e8a81a825605c0200f8004f2a16d73023340e44aa2009a0b629a21b8a779111480ed9ab498410a023140540200e8a81a82d605c0200f800000000000000000000000000000000000000000000000023fe498410a023140540200e8a81a825605c0200f800000000000000000000000000000000000000000000000017fe098450a023140540a00e8a81a82d205c0200b90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6498450a023140540a00e8a85a82d605c0200f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8498450a023140540a00e8a85a82d205c0202f90"⟩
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
end Thomson18.Deletion.Images.Fall.S106.C036
