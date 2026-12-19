import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 406792 through 406794 of forest segment 198 (2 roots,
walk cost 534). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S198.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "17fe6058302128150500e8502a8d00ae0114b0055080000000000000000000000000000000000000000000000017fe2058312128150500e8502a8d00ae0114b0055081c142891315a078ce912e0c604f14804e23cab534c3822b75482058312128150500e8502a8d00ae0114b0055000000000000000000000000000000000000000000000000017fe2058312128150500e8502a8d00ae0114b0015080000000000000000000000000000000000000000000000017fe2058312128150500e8502a8d00ac0114b1055001662a07161e02781440b92d624e202e250b950791a819b6a1102058312128150500a8502a8d00ae0114b0055082255204e605a078d6921e06884ec4acaf2384080ccd522f76342058312128150500a8502a8d00ae0114b0055000000000000000000000000000000000000000000000000023fe2058312128150100e8502a8d00ae0114b0055000000000000000000000000000000000000000000000000007fe2058302128150500e8502a8d00ae0114b0055081ea70d81488eb344ad8008830e2f2351058127285ca60af86052058302128150500e8502a8d00ae0114b001508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "86058312128150500e8502a8d04ae0114a105708"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "76058312128150500e8502a8d04ae0114b105508"⟩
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
end Thomson18.Deletion.Images.Fall.S198.C002
