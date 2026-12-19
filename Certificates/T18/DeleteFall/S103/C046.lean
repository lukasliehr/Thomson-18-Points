import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 212389 through 212394 of forest segment 103 (4 roots,
walk cost 210). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S103.C046
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "c573461381845a62f522022848f724e330971821a062a7c00d49d470a120140540a00e8a88aa340101a0017880c573461381845a62f522022848f724e330971821a062a0045449d470a120140540a00e0a88aa340101a001788000000000000000000000000000000000000000000000001bfe49d470a020140540a00e8a88aa340111a00178802782d20208a83398f6aa230bc86195c26a2074ac0a8b02d81149d450a120140540a00e8a88aa340111a0017880cd4a065090ec72dea88a00184a7820c47b931629a2581fcc6b49d450a120140540a00e8a88aa340111800178802782d20208a83398f6aa230bc86195c26a2074ac0a8b3b445249d450a120140540a00e8a88aa340101a001788000000000000000000000000000000000000000000000001bfe499470a120140540a00e8a88aa340111a0017880c573461381845a62f522022848f724e330971821a0629ffc54495470a120140540a00e8a88aa340101a001788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "849d4702120140540a00e8a88a8340915f800530749d470a120140540a00e8a88aa340911a001788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "849d4702120140540a00e8a88aa340914b805508849d4702120140540a00e8a880a340915f845420"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S103.C046
