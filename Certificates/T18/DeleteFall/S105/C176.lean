import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 216362 through 216364 of forest segment 105 (3 roots,
walk cost 403). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S105.C176
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "1ffe4954702120140540a00e8a88a808bc484228408000000000000000000000000000000000000000000000001ffe4954702120140540a00e8a88a808b448422a408144395ed639683242314011009aa62d31321e77408328792d924954702120140540200e8a88a808bc4842285080000000000000000000000000000000000000000000000023fe4954702120140540200e8a88a808bc4842285000000000000000000000000000000000000000000000000013fe4954702120140540200e8a88a808bc48420a5080000000000000000000000000000000000000000000000023fe4954702120140540200e8a88a808bc4802285080000000000000000000000000000000000000000000000023fe4954702120140540200e8a88a808bc4042285080000000000000000000000000000000000000000000000023fe4954702120140500200e8a88a808bc4842285080000000000000000000000000000000000000000000000013fe4954302120140540a00e8a88a808bc48422a4080000000000000000000000000000000000000000000000023fe4954302120140540a00e8a88a808bc48022a4080000000000000000000000000000000000000000000000023fe4954302120140540a00e8a88a808b448422a408"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74954702120140540a00e8a88a80a506a5205790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "54954702120140540a00e8a88a80afc48422a508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74954702120140540a00e8a89a80afc2a5008428"⟩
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
end Thomson18.Deletion.Images.Fall.S105.C176
