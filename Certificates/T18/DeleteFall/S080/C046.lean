import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 165884 through 165885 of forest segment 80 (2 roots,
walk cost 545). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S080.C046
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "18b700e52186d14530521e13102f44603289aa62d2703bb6006695c11a020140500a00e82902a35421b5002b8018b700e52186d14530521e13102f44603289aa62d2703bf0463695c11a020140500a00e82902a3542135002b800000000000000000000000000000000000000000000000013fe695c11a020140500a00e02942a35421b5002b80000000000000000000000000000000000000000000000001bfe695c11a020140500a00e02942a3542135002b80000000000000000000000000000000000000000000000001bfe695c11a020140500a00e02942a35021b5002b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8695c11a020140500a00e82942a35421b5802a88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7695c11a020140500a00e82942a35421b5002b88"⟩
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
end Thomson18.Deletion.Images.Fall.S080.C046
