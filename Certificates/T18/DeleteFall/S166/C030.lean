import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 340181 through 340184 of forest segment 166 (4 roots,
walk cost 790). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S166.C030
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1bfe519050a021148520a8aba149c00890454007a10000000000000000000000000000000000000000000000001bfe519050a021148520a8ab8149c00890454403a30000000000000000000000000000000000000000000000001bfe519050a021148520a8ab2149c00890454407a101eb12587284881b951036062062613605721805a4ef50f9a820519050a021108520a8ab8148a4089145444a82002c03a2850967218af1c1a96888e0c12b0310629c6a8bc75066519050a021108520a8ab2149c00890454407a1022a2b1271186d2396f0220188486438b06898a79d2b00f0283b519050a021108520a8ab2148b4089145444a8000e0618515346e23ca85c029608c853c6b0122e29d2d0c2a5886519050a021108520a8ab2148a4089145444a820"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6519050a021148520a8aba148b4089145444a820"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7519050a021148520a8aba149e00890454403a30"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7519050a021148520a8aba149c00890454407a30"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7519050a021148520a8aba149f00890454401a30"⟩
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
end Thomson18.Deletion.Images.Fall.S166.C030
