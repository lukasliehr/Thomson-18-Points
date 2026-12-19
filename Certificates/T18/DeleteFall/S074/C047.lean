import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 152036 through 152041 of forest segment 74 (5 roots,
walk cost 1153). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S074.C047
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1bfe61d8702120148500a00d70145442a8102c05588000000000000000000000000000000000000000000000001bfe61d8702120108500a00d70145442a8102c055c01618a0c760a03791c50254d7a4e502e211398d2190a80f1c8ee61d8702120108500a00d60145442a8102c055c00000000000000000000000000000000000000000000000023fe61d8702120108500a00d60105442a8102c055c00000000000000000000000000000000000000000000000023fe61d8702120108500a00d20145442a8102c055c00000000000000000000000000000000000000000000000023fe61d8302120108500a00d60145442a8102c055c0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "761d8702120148500a00d70145452a8142c05588"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "761d8702120148500a00d70145452a8102c055c8"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "861d8702120148500a00d70145452a8143c05508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "761d8702120148500a00d70145452a8107c05448"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "861dc702120148500a40d70145452a8015815088"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S074.C047
