import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 339980 through 340024 of forest segment 166 (7 roots,
walk cost 404). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S166.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "211305e3709a0611653a548845ab49ca11006f2198a7227c083519050a021108520a8ab8141542a91454040448230285a3711e05096649d888c12b684a7180447a98672198195519050a021108520a8ab8141542a81454040448000000000000000000000000000000000000000000000001bfe519050a021108520a8ab2141542a81454040448"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7519050a021140520a8abb552a4225004234a8108519050a021140520a8abb552242700068105a28"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8509450a021148520a8aaa1495426035422054507509450a021148520a8aaa14954260154220d450"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "7519050a021148520a8aba1495422911121454407519450a021148520a8aba149542a11454040448"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "5519050a021148520a8aba149542a91454040448"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S166.C006
