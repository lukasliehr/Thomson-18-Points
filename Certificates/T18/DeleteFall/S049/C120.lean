import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 101526 through 101532 of forest segment 49 (3 roots,
walk cost 258). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S049.C120
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "1bfe5118112021108520ac0a85415536054ec010e000000000000000000000000000000000000000000000000017fe5118112021108520ac0a85415536044ec010e000a6844490282b3b1ed221c373ca12190a608f088c0d4af870305118112021108520ac0a85415536014ec010e000000000000000000000000000000000000000000000000017fe5118112021108520ac0a85415526054ec010e000000000000000000000000000000000000000000000000013fe5118112021108520ac0a85415436054ec010e000aa6b0670188b4c5d00a1e2310257b9103898a8a5a01ad3c0d05118112021108520ac0a85415426054ec010e001075c40a1c04f0b8cd4958472906205ec1c605101693b72806a5118112021108520a40a85415536054ec010e001075c40a1c04f0b8cd4958472906205ec1c605101693b7ea9545118112021108520a40a85415536044ec010e000000000000000000000000000000000000000000000000023fe5118112021108520a40a85415436054ec010e000000000000000000000000000000000000000000000000023fe5118112021100520a40a85415536044ec010e000000000000000000000000000000000000000000000000023fe4118112021108520ac0a85415426054ec010e00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "75118112021108520ac0a85415536054fc010e0875118312121108520ac0a85415536054f0013408"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "75118112121108520ac0a85415536054d001bc08"⟩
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
end Thomson18.Deletion.Images.Fall.S049.C120
