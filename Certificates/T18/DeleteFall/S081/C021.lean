import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 165940 through 165960 of forest segment 81 (5 roots,
walk cost 590). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S081.C021
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "18d040ae7a62458ce24182a4b96c844e050ca26a0c40bf02874695c312120140500a00e82902a35421038055080a470523028cf3c1915a1a22190f0946a688e98c18072efb419695c312120140500a00e02942a35421038055080000000000000000000000000000000000000000000000023fe695c312120140500a00e02902a35421038055080000000000000000000000000000000000000000000000023fe695c312120140500a00e02842a35421038055080000000000000000000000000000000000000000000000023fe695c312120140500a00c82902a354210380550812232ca35022181dee431a449ca4089cb88ccf6819042b00434495c312120140500a00e82942a35421038055080000000000000000000000000000000000000000000000023fe495c312120140500a00e82902a35421038055080000000000000000000000000000000000000000000000023fe495c312120140500a00e02942a3542103805508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7695c312120140500a00e82942a354200b815d088695c312020140500a00e82942a354217d000b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6695c312120140500a00e82942a354210b815508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8695c31a120140500a00e82942a354211a801588"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7695c312120140500a00e82942a354214b805508"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S081.C021
