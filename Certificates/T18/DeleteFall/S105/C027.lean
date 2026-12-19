import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 215276 through 215286 of forest segment 105 (8 roots,
walk cost 310). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S105.C027
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "3205c25322f82d09394cd49d0d028cb2146113e0c747999bc49d440a020140540a00a8a89aa05a802a80219822852d2f21e06004651358e8a580105cf6c14822ca331d115af49d440a020140440a00e8a89aa0da802a802188003205c25362c7ad09394d0480ed520cb2146113e0c746d2dc349d440a020140440a00e8a89aa05a802a802198"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "849d450a020140540a00e8a89a00dd0295201790849d450a020140540a00e8a89a00df0295200790649d450a020140540a00e8a89a00dc0295201f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "849d450a020140540a00e8a8daa0da002f802418749d450a020140540a00e8a8daa0da000f902818849d450a020140540a00e8a8daa0d8002b803518849d450a020140540a00e8a8daa0da802a802198"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "649d450a020140540a00e8a8daa0d8002f803418"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S105.C027
