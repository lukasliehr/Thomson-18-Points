import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 107472 through 107481 of forest segment 52 (3 roots,
walk cost 145). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S052.C047
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1cf685404890781a251ad8429e117844d5a5062006a733cb81d7198102121108520a40a955155268002c0034181cf890c038d096c18a1156179a11394244256d1394303098c7f7198102121108520a40a955115278002c0034180ee1152b831ed418618900a1ad304298069e26708af2074751d7198102121108520a40a955115270002c003418"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "77198102121108520a40a955555278012c00341877198102121108520a40a95550127a012c10aaa087198102121108520a40a95550126a01ac10aaa0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S052.C047
