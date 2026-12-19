import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 238913 through 238935 of forest segment 116 (13 roots,
walk cost 1770). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C145
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "23fe699410a020140540a00e2a8caa05401881017880000000000000000000000000000000000000000000000023fe68d410a021140540a00e2a88a8054010b9604201871c02b51a22681c4425e54b8253c58b10e0a011e869bb211268d410a020140540a00e2a8caa05401881017880000000000000000000000000000000000000000000000023fe68d4102021140540a00e2a8ca8054010b9154000000000000000000000000000000000000000000000000023fe61d4102021140540a00e2a8ca8054010b9154000000000000000000000000000000000000000000000000023fe6154102021140540a00eaa8ca8054010b915400"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "769d410a021140540a00eaa8caa054018e100788769d410a021140540a00eaa8caa054018d100b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d410a020140540a00eaa8caa0540194100f98"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "869d410a020140540a00eaa8caa0540190101f98"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d410a020140540a00eaa8caa054019c100f88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "769d410a020140540a00eaa8caa054019a101788869d410a020140540a00eaa8caa054019e100788769d410a020140540a00eaa8caa0540198101f88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "169d4102021140560a00eaa8caa0d4010b915400"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨2,hex% "769d410a021140540a00eaa8caa0d4000f910418869d410a021140560a00eaa88a80d4010b960520"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "169d4102021140540a00eaa8caa0d4010f915400"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "569d410a021140540a00eaa88a80d4010f960520"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 13 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C145
