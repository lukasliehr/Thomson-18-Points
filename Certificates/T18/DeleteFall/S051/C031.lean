import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 104629 through 104639 of forest segment 51 (2 roots,
walk cost 221). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S051.C031
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "208628490bc0e1b4f1219652454833c2e640a200ced5a6a103a511c112021100520ac0a854c85270012a14aa2004449a05785c088da8530eb3b569288037902e640d1523e2929511c112021100520ac0a854c81270012a14aa200000000000000000000000000000000000000000000000023fe511c112021100520ac0a854485270012a14aa200000000000000000000000000000000000000000000000023fe511411a021108520a80a854c85274004a14a8200000000000000000000000000000000000000000000000023fe5114112021108520ac0a854c85274004a14a82020c4284702c312b52e219e3444243414e2bd8238c0d4aea103a411c11a021100520ac0a854c852d0002a94aa200000000000000000000000000000000000000000000000023fe411c11a021100520ac0a854c812d0002a94aa2004921a0d71de858ca0530310352b608e38214e2bcd1093e2929411c11a021100520ac0a8544852d0002a94aa20"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6511c11a021100520ac0a854c852f0012a94aa20"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "4511c11a021108520ac0a854c85274014a14aa20"⟩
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
end Thomson18.Deletion.Images.Fall.S051.C031
