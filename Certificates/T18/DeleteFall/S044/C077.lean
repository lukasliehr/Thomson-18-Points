import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 90947 through 90962 of forest segment 44 (11 roots,
walk cost 1283). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S044.C077
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "23fe3198112020108520a40a85545522a04a8110e080000000000000000000000000000000000000000000000023fe3198112020108520a40a85545522a04a81107080000000000000000000000000000000000000000000000013fe3198112020108520a40a85545522a04a4112f00000000000000000000000000000000000000000000000001ffe3198112020108520a40a85545522a04a4112e080000000000000000000000000000000000000000000000013fe3198112020108520a40a85545522a04a4112b08000000000000000000000000000000000000000000000001ffe3198112020108520a40a85545522a04a4110f08000000000000000000000000000000000000000000000001ffe3198112020108520a40a85545522a04a4102f0806b885e752202701a4495867a5a72860b1a98011228719af8fd3198112020108520a40a85545522a0484112b080ab620e3090c96aa2f03a02284823be06439a98a98058e860b73198112020108520a40a84545522a04a4112f00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "87198112020108520a40a855541275002aa15710"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "77198112020108520a40a85555522504a8115710"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "87198112020108520a40a85555522f04a811071077198112020108520a40a85555522c04a8111f1077198112020108520a40a85555522d04a811171087198112020108520a40a85555522404a8115f10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "77198112020108520a40a85555522e04a8110f10"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "17198112020108520a40a85555522a04a8110f18"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "87198112020108520a40a85555522a048411af08"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "87198112020108520a40a85555522a04a4112f08"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "87198112020108520a40a85555526a010700ae18"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S044.C077
