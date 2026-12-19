import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 174933 through 174941 of forest segment 85 (6 roots,
walk cost 342). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S085.C030
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "22e4056d3b05003c891a8a68a0d0629a223d600946971fcbc84699450a221140400a00e8298aa2d08021902a880000000000000000000000000000000000000000000000023fe499450a221140500200e828caa2c2802b80a018"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "8699450a221140500a00e829caa2c2802b90a0185699450a221140500a00e829caa2c2800b80a9188699450a221140500a00e829caa2d2800b8029185699450a221140500a00e829caa2c200ad100b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "5699450a221140500a00e829caa2c2802b80a118"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7699450a221140500a00e829caa2d28021902a88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S085.C030
