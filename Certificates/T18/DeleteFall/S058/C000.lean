import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 119233 through 119662 of forest segment 58 (29 roots,
walk cost 810). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S058.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "13fe69dc51a021140500800e00f05440a802a8085880000000000000000000000000000000000000000000000023fe495c312120140500800e00e45450a84e02117800000000000000000000000000000000000000000000000023fe095c312120140500800e00f45450a86e0011780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨7,hex% "7491c11a021140520840e00f45450a86e025aa808695c312120148500840e00f45450a86a02155808695c312120140500800e00f45450a86a0215f808695c11a021140500800e00f45450a86a021af808695c11a021140520840e00f45450a86a021aa808695c11a021140500800e00f05450a8ea021af808695c11a021140520840e00f05450a8ea021aa80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨6,hex% "8699c512020148500840e00f45450a85aa0155807699c512120148500840e00f45450a85a801558076998512120148500840e00f45450a85a80555807495c31a120140500800e00f45450a86e0211f807495c11a021140500800e00f45450a86e021af808495c11a021140520840e00f45450a86e021aa80"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "8699c10a021140520840e00f05452a8aa025aa80769dc512020140500840e00f45450a81aa815580769dc51a021140500800e00f45450a80aa8185888699c512020140500840e00f45450a85aa815580"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨8,hex% "7695c10a021140520840e00f45452a86a021aa807691c10a021140520840e00f45452a86a025aa808695c30a120140500800e00f05452a8ea0211f808695c10a021140500800e00f05452a8ea021af808695c10a021140520840e00f05452a8ea021aa808691c10a021140520840e00f05452a8ea025aa80869dc30a120140500800e00f05452a8aa0211f80869dc30a021140500800e00f05452a8aa0212f80"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7695c10a021140500800e00f45452a86a021af80"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7695c30a120140500800e00f45452a86a0211f80"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨2,hex% "86998502120148520840e00f45452a85a805550086998502121148520840e00f45452a85a8055400"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 29 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S058.C000
