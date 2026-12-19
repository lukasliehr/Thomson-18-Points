import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 215174 through 215175 of forest segment 105 (2 roots,
walk cost 342). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S105.C008
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "23fe49d450a020140540200e8a89aa0528114102b800000000000000000000000000000000000000000000000023fe49d450a020140540200e8a89aa0428114102b900102058e50a237ad09394cd4c0ec034cb2146113d0a7443708d49d440a020140540200e8a89aa0528194102b9010252d3121c06185856bdd060041195cf6c54822cf0326dbdc349d440a020140540200e8a89aa0528194102b80051525902b423580c4438ef83002534ef70c2559111498bb1b649d440a020140540200e8a89aa0528194002b900102058e50a237ad09394cd4c0ec034cb2146113d0a747369ae49d440a020140540200e8a89aa0528114102b9000e2059050a236ad09394cf4b0103b4cb2146113d0a745b067b49d440a020140540200e8a89aa0528114102b80000000000000000000000000000000000000000000000001bfe49d440a020140500a00e8a8da20528194102b900ef8296e22226624051844d4be0c01dae32a2822c61115639af49d440a020140500a00e8a8da20528194102b801717844e2b203480c43a90d825ec02a22384655910d71bb69bc49d440a020140500a00e8a8da20528194002b900000000000000000000000000000000000000000000000023fe49d440a020140500a00e8a8da20528114102b900000000000000000000000000000000000000000000000023fe49d440a020140500a00e8a8da20528114102b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d450a020140540a00e8a8daa0528194102b90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "849d450a020140540a00e8a8daa0568194100b90"⟩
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
end Thomson18.Deletion.Images.Fall.S105.C008
