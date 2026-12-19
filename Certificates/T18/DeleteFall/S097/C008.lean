import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 198817 through 198821 of forest segment 97 (4 roots,
walk cost 225). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S097.C008
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "145131ab3443003c6923907520c26b9912040b80caf49f2b466699450a021100500800e8a9007e2a8584002b880c1545ec5b4ae21c6802450701a85316f110d149ca180ffc885699450a021100500800e8a9007e2a05a4002b8815048d8012c2d338f143c85240464355178ca7005cb4b2549c0699450a021100500800e8a9007e2a04a4002b880412016d4b1113c1cf30caa41885629a05a4e30bc5183bcf08f699450a021100500000e8a9007e2a858500ab80000000000000000000000000000000000000000000000001ffe699450a021100500000e8a9007b2a858500ab801840806b5360f438d139522225065458b09c65141a07ba71db3689450a021100500000e8a9007e2a858500ab80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8699450a021100500800e8a9007f2a85a5002b886699450a021100500800e8a9007f2a85a4002f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8699450a021100500800e8a9007f2a85a5802a888699450a021100500800e8a9007f2a858500ab88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S097.C008
