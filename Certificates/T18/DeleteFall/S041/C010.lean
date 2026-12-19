import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 84466 through 84497 of forest segment 41 (15 roots,
walk cost 868). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S041.C010
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "17fe7190502021108520a40a05505532824f4012e000000000000000000000000000000000000000000000000017fe3190502121108520a40a05545572824e8005c080000000000000000000000000000000000000000000000023fe3190502101108520a40a05545572824e8005c080000000000000000000000000000000000000000000000013fe3190502021108520a40a05545572824f8011e0014b31c28024902bd911b9a2220c209611531cf3a4606ae59c833190502021108520a40a05545572824f0010e080000000000000000000000000000000000000000000000017fe3190502021108520a40a055455728245604aa00161425af8a985310e080c4e58d806a62a73ca741841813680723190502021108520a40a05544572824f8011e0018d0a40a1c4902bcce5a0e2520c48446c708253a5607b6f28223190502021108520a40a05541572824f8011e0014b31c28024902bd911b9a2220c209611531cf3a4606ae220853190502021108520a40805545572824f8011e00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "67190502021108520a40a05545572824f4012e08871d0702021100520a40a05545572825d4012a80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨5,hex% "87190502121108520a40a05545572824e0017c0877190502121108520a40a05545572824f0013c0887190502121108520a40a05545572824d001bc0887190502121108520a40a055455728255c04a80817190502021108520a40a05545572824fc010e08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "67190502121108520a40a05545572824e8015c08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨4,hex% "87190502021108520a40a05545572824d001be0887190502021108520a40a05545572825d600aa0877190502021108520a40a055455728255604aa0887190502021108520a40a055455728255e04a808"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "87190502021108520a40a05545572824e0017e0867190502021108520a40a05545572824f0013e08"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "77190502021108520a40a05545572824f8011e08"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 15 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S041.C010
