import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 205006 through 205011 of forest segment 100 (2 roots,
walk cost 242). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C030
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1e853007309a38916971601386234b8af2418b1190a036ba4ea495c10a021140520a00a8a84aa37000aa808188000000000000000000000000000000000000000000000001bfe495c10a021140420a00e8a94aa37020aa8081880c143c6559200889c7625aa3a5c508d6013c91629a682206c2d495c10a021140420a00e8a94aa37000aa808188"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495c102020148500a40e8a94aa37021aa015580"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495c10a021140520a00e8a94aa37020aa818188"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S100.C030
