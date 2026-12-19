import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 257378 through 257476 of forest segment 125 (19 roots,
walk cost 2041). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S125.C042
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "1ffe691c10a021140520a00f2284aa241c0a840aa100c2415310a9ac72c6703c90600474a0ca6bc91704b058c195ad6914102021140560200eaa84aa241c15400aa100000000000000000000000000000000000000000000000017fe690c10a021140540a00f0284aa2d404a84007900000000000000000000000000000000000000000000000023fe690c10a021140500a00f0284aa2d404a840079010068cd121d7063c4e51429620c479d230454d12dc50c03659f690c102021140560a00f2a84a8241c15400aa1010068cd121d7063c4e51429620c479d230454d12dc50c03759f690c102021140560200f2a84aa241c15400aa100000000000000000000000000000000000000000000000023fe690c102021140540a00f2a84aa2c1c15400aa0018f1a13122dca3b4c02845060209345486b8e51ade1113fc59d690c102021140540a00f2a84aa281c15400aa1000e51cb122de3408cd624306013020d4f11dc56ad060c5a5db0681c10a021140520a00f2284aa241c0a840aa10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "8691c10a021140560a00fa284aa2c1c0a840aa107691c102021140560a00faa84aa2c1c15400aa108691c102021140560a00faa84aa2d08154002b907691c10a021140560a40f8084aa2d544a8040a488691c10a021140560a40f8084aa2d544a8400a488691c10a021140560a40f8284aa2d540a8048848"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "86918102021140540a00faa84aa2d28554002b9086918102021140540a00faa84aa2d60554000f908691c10a021140560a00f8284aa2d084a8402b90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6691c10a021140540a00fa284aa2d600a8400f90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7691c10a021140540a00fa284aa2c280a840ab90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "8691c10a021140540a00fa284aa2c3c0a840aa10"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "1691c10a021140540a00f8284aa2d604a8400f90"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "1691c10a021140540a00f8284aa2d284a8402b90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "7691c10a021140540a00f8084aa2d604aa400f90"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "8691c10a021140540a00f8084aa2d284aa402b907691c10a021140540a00f8084aa2d204aa402f90"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨2,hex% "8691c10a021140540a00faa84aa2d6000f800c188691c10a021140140a00fa884aa2d6000f902a48"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append (single data9 hit9))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 19 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S125.C042
