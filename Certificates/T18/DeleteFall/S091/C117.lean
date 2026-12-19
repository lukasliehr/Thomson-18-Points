import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 188316 through 188328 of forest segment 91 (5 roots,
walk cost 181). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S091.C117
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "17fe491450a221140540a00e8289a0291c22500b4280000000000000000000000000000000000000000000000023fe491450a221140540a00e8289a0291c22400b4281a4130c849dc1802235156f29c098b8235b14d1408f41a0797d491450a221140540a00e8289a00d1c225009428"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "1491450a221140560a00e8289a02d5c22500b4287491450a221140560a00e8289a02d5c23500b028"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "8491450a221140560a00e8289e02d08235202b908491450a221140560a00e8289c02d5c2350070288491450a221140560a00e8289c02d5c235205028"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S091.C117
