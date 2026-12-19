import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 318604 through 318633 of forest segment 155 (4 roots,
walk cost 298). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S155.C027
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1bfe495470a120100540a8aa00e8a800d26a120155014858e0d7b125218070b85103562629f14c08641dc1197d3073495470a120100540a82a00e8a800d26a12015500cc409d06bce91a80522c310314d5c04643d3120cee0948981f495450a120100540a8aa00e9a0087a205029428"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74954702120100540a8aa00e9a000fa15812b520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8495470a120100540a8aa00e9a008fa20502b42864954702120100540a8aa00e9e000fa158123520"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7495470a120100540a8aa00e8a808d26a5201550"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S155.C027
