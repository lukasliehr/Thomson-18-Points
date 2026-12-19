import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 206758 through 206762 of forest segment 100 (3 roots,
walk cost 563). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C289
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "13fe699450a120148500a00c8a98aa2d400158012880000000000000000000000000000000000000000000000023fe699450a120148500a00c8a98aa2540015801288000000000000000000000000000000000000000000000001ffe699450a120148500a0048a98aa2d40015801288000000000000000000000000000000000000000000000001ffe699450a120148100a00c8a98aa2d400158012880000000000000000000000000000000000000000000000023fe699450a020148500a00c8a98aa2d400158012880000000000000000000000000000000000000000000000023fe699450a020148500800e8a98aa2d400158012880000000000000000000000000000000000000000000000023fe699450a020148400a00e8a98aa2d40015801288"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "6699450a120140500a00e8a9caa2d40015011b886699450a120148500a00e8a9caa2d40015011388"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "5699450a120148500a00e8a9caa2d40015811288"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S100.C289
