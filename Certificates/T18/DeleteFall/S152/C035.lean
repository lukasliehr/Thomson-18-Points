import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 313271 through 313306 of forest segment 152 (8 roots,
walk cost 335). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S152.C035
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "8938a114286b0302d2b8cf634022190a82de11c52e29f0fc0b49d4702120108540a8aa00e0aa3601007405608"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d4702120108540a8aa00e0aa3609007415608"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨7,hex% "84910502021108560a8aa40e0aa37095aa05540084914502120108540a8aa00e0aa37095a8015740849d4702120108540a88200e0aa3609157402ac0849d0700120108540a8aa00e0aa3609117455028849d470a120108540a88200e0aa3609117402ac0849d0708120108540a8aa00e0aa3609117455020749d4702120108540a8aa00e0aa3609017415208"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S152.C035
