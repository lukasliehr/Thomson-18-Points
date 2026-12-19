import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 294513 through 294529 of forest segment 143 (8 roots,
walk cost 599). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S143.C074
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "20b6094f3b4312a0890186e4458053e0d219623942e48c77882491411a023150540a00d380b4a1150050502b80000000000000000000000000000000000000000000000001bfe491411a023150540a00d380b4801d0050502ba0000000000000000000000000000000000000000000000001bfe491411a023050540a00d380b4811d0050502f80000000000000000000000000000000000000000000000001bfe491411a021150540a00d380b4811d0050502f80000000000000000000000000000000000000000000000001bfe491410a023150540a00d380b4811d0050502ba00000000000000000000000000000000000000000000000023fe491410a022150540a00d380b4811d0050502f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "7491411a023150540a00d380b4a11d2050502ba08491411a023150540a00d380b0811d205050afa07491411a023150540a00d380b4811d2050502fa0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7491411a023150540a00d380b4811d0070502fa0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "8491411a023150540a00d3c0b0811d200780ae287491411a023150540a00d380b4a11d0070502ba0"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7491411a023150540a00d3c0b0811d202f80a428"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7491411a023150540a00d3c0b4811d2025202b88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S143.C074
