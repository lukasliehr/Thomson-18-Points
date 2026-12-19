import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 315993 through 315995 of forest segment 154 (3 roots,
walk cost 648). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S154.C029
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1511bc815820249dcd41985825c52057138cc2035e86283684869d4702120100540a8aa00e8a808d240520154012d1c441401c47960b51987714e9804838ac02321ed62825c6869d4702120100540a8aa00e8a8085240520545020e5b5233a9e488181288c83c530715ea681611a18221aecc3369d4702120100540a8aa00e8a8025240520545018e2bcc26862080d692214749dd05c4a12080d78ccc5231046c69d0702120100540a8aa00e8a80a524052055400c35818e3c4500bca95208d520cc035e320971286093bae147a69c4702120100540a8aa00e8a80a5240520554000d1988a624a80c04f3c5cb1188182c0c5206e4b5e53c73a43b69c4702120100540a8aa00e8a80a52405205450"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d4702120100540a8aa00e8a80a52605205550"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4702120100540a8aa00e8a80a50605205750"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "669d4702120100540a8aa00e8a80ad2605201550"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S154.C029
