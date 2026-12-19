import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239694 through 239719 of forest segment 117 (4 roots,
walk cost 878). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S117.C036
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1860a900208a75ba2f6a603284861c4ee135104ac0a7b32548569d4302120140140200eaa88aa007c00c115c080000000000000000000000000000000000000000000000023fe69d4302120140140200eaa88aa007c00c105c080000000000000000000000000000000000000000000000023fe61d4302120140540a00eaa888a085c0541054200000000000000000000000000000000000000000000000013fe49d4302120140540a00e2a8c88005c1551054200000000000000000000000000000000000000000000000013fe49d0302120140540a00eaa8c88005c1551054200000000000000000000000000000000000000000000000023fe29d0302120140540a00eaa8c880054155105420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d4302120140540a00eaa8caa005c148105518"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "569d4302120140540a00eaa8c8a085c155105420"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d4302120140540a00ea08caa085c15510aa40"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d4302120140540a00eaa8caa007c00c115c08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S117.C036
