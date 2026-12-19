import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 167707 through 167721 of forest segment 81 (6 roots,
walk cost 627). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S081.C149
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "14063dc141a05891634b4473a5cd13cb11ac0a41881640d285f4918512221140520a40e82902a27004aa8554001041458a82de5704e04986d72d270354c1c4a24402f3128687a4918112221140520a40e82902a37004aa8554000000000000000000000000000000000000000000000000023fe4918112221140520a40e82902a37004aa8154001a582061381c47aa2b325822bce98848613963821a062b6e46b4910512221140520a40e82902a37004aa8554000000000000000000000000000000000000000000000000023fe4910512221140520a40e82902a37004a885540008a119d1640af0a00959c6d6290d02c702184e4c42f397351084910512221140520840e82902a37004aa8554001c11c14661624781026a4eb4b8f11ac0d1142c521e48187351f4910112221140520a40e82902a37004aa85540006b0a1b07c52c1180551c8e531606a2034b846206277949d1604110512221140520a40e82902a37005aa055400"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7491c51a220148500a00e82942a37005aa0117807491c51a220148500a40e82942a37005aa011580"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74918512221140520a40e82942a37005aa855400"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "7491c51a221140520a00e82942a37005a1802a888491c51a221140520a00e82942a37005a1002b8884918512220140520a40e82942a37005aa855500"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S081.C149
