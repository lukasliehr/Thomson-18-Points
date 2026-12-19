import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 194970 through 194970 of forest segment 95 (1 roots,
walk cost 257). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S095.C026
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1223120c6ad0f1a8053b831035025b1468a46f238f0096d38cd4910502222140560a40e8289e02d105540034200c86386a4ac24395ed88202184ae23d4c5c0f1321a04881ecad4910502222140520a40e8289e02d505540034200e0599ea4c44e0b4ac1a090501a8311ec58a2e284693c3e28ca4910502222140520a40e8289e02d445540034200c049e0a5b8b10b4482306f4340a3096c791d148c253c2ac17a4910502222140520a40e8289e02d14554003420000000000000000000000000000000000000000000000001ffe4910502220140560a40e8289e02554555021420000000000000000000000000000000000000000000000001bfe4910502022140560a40e8289e02554555003420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "54910502222140560a40e8289e02d54555023420"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S095.C026
