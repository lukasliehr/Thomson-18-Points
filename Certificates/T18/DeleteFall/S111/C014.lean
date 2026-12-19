import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 228185 through 228187 of forest segment 111 (2 roots,
walk cost 176). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S111.C014
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "10d2a47182dec710e03082a62d2782140744a3799a20920b008699410a120140500a00eaa94022d4011784552000d40a0c1c48e2bcc93a82b534c88300223c653a56e0c52a428699410a120140500a00caa94022d401178455200000000000000000000000000000000000000000000000023fe699410a120140500a00caa940225401178455200000000000000000000000000000000000000000000000023fe699410a120140500a00caa94020d401178455200000000000000000000000000000000000000000000000023fe689410a120140500a00caa94022d40117845520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7699410a020140500a00eaa9caa2d4001f811818"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6699410a120140500a00eaa9c022d4011f845520"⟩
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
end Thomson18.Deletion.Images.Fall.S111.C014
