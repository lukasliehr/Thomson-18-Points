import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 207372 through 207376 of forest segment 101 (3 roots,
walk cost 421). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S101.C118
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "8c5a0234814589a0e69de2394241c1e95b846445806a95e00769d4702020140500a00e8a98aa0ae0128100f8007079ca011109729ab899811c1e728486425c26aa2b0327306169d4702020140500a00e8a98a80ae0128100f8008b53c234012581a2d61dc229dc120e0f4ac46445806a95d80769d4702020140500a00e8a8caa0ae0128100f80000000000000000000000000000000000000000000000001bfe69d4702020140500a00e8a84aa0ae0128100f8016608e11530850344e3bd096344432a2b00470425c579dc6c1b69d4702020140500a00e8898aa0ae0128100f801c1129917b5074986502c90601715344e3a506204af80c7b84e69d4702020140500a00e888caa0ae0128100f801a13291183987588a30248f62c0a8a4ee1350f2848680c4044e69d4702020140500a00e0a8caa0ae0128100f801af888c41958e59d488052078e088a4e5090cd5316e10236c7769d4702020140500a00c8a98aa0ae0128100f8007079920110e8729ab895811c1e7284866a12e12a2b0339753b69d4702020140500a00c8a98a80ae0128100f8004f411a1018674b9518316520e06688253bd0a0393162e3304a69d4702020140400a00e8a98aa0ae0128100f801855a4ee7b60688540208683a56c545e5701a880c22311efc8269d4702020140100a00e8a98aa0ae0128100f80000000000000000000000000000000000000000000000001bfe69d4702020140100a00e8a8caa0ae0128100f800a95306130164821ed71e2209ca32392f8184b8a1a062998c3e49d4702020140500a00e8a8caa0ae0128100f80000000000000000000000000000000000000000000000001bfe29d4702020140500a00e8a9ca80ae0128100f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869d4702020140500a00e8a9caa0af0128100790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4702020140500a00e8a9caa0ae0128100f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d4702020140500a00e8a9c0a0bf0454200790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S101.C118
