import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 228880 through 228905 of forest segment 111 (8 roots,
walk cost 182). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S111.C075
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "ec0920b344ad0386f1250a53486441801062b4b8a379e23c6c699410a020140500a00eaa8caa28a800b80a818000000000000000000000000000000000000000000000001bfe68d410a021140520a00eaa9c0a054008b9454202291b02a59604781c241da68a4e50b96c80c40521e469bba08068d410a021140520a00eaa9c08054008b945420000000000000000000000000000000000000000000000001bfe68d410a021140520a00eaa8c0a054008b9454200000000000000000000000000000000000000000000000017fe68d410a021140520a00caa9c0a054008b9454200000000000000000000000000000000000000000000000023fe68d410a021140520200eaa8c0a054008b9454200000000000000000000000000000000000000000000000023fe68d410a021140520200caa9c0a054008b945420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "869d4102021140520a00eaa9caa054018b915400869d410a020140500a00eaa9caa054018a111788869d410a021140500a00eaa9caa054018a1107887699410a020140500a00eaa9caa2ca808390aa088699410a020140500a00eaa9caa2ca802b80a1188699410a020140500a00eaa9caa2ca800b80a918"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "869d410a021140520a00eaa9c82054018b905520769d410a021140520a00eaa9c0a054018b945420"⟩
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
end Thomson18.Deletion.Images.Fall.S111.C075
