import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 100580 through 101141 of forest segment 49 (10 roots,
walk cost 187). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S049.C032
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨8,hex% "87118112120108500ac0a854155340591505f8088711c11a120108500ac0a854155340591505e8005711c11a020108500ac0a854155340591505ea008791c11a020100500ac0a854155340591505aa8085158312120108500ac0a85415524056409dd50085958312120108500ac0a85415524056409d550087198712120108500ac0a8544554d084540485188719c512020108500ac0a8544554aa854a04a808"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "87158312120108500ac0a854155340591505d00887118312120108500ac0a854155340591505f008"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S049.C032
