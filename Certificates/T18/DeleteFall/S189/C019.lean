import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 387285 through 387285 of forest segment 189 (1 roots,
walk cost 78). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S189.C019
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1ffe611c310128150100d5028509540a505a08057101318180b41c6f238ad5058283d06205838ad4e29d2013615066411c312128150500d502850d5008505a080571002f134f0894c34394c011695b2067102501da95090f88e2008e411c310128150500d502850d500a505a080571002d50d31410cb8304e015e761c248190f6ac09129c588fc41a4011c310128150500d502850d500a505a0805710"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8611c312128150500d502850d540a505a0805710"⟩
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
end Thomson18.Deletion.Images.Fall.S189.C019
