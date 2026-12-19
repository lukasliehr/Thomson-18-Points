import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 207215 through 207218 of forest segment 101 (3 roots,
walk cost 348). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S101.C080
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "17fe69d450a020140500a00e8a8caa0c8002b8034180000000000000000000000000000000000000000000000023fe69d450a020140500a00e0a8caa0c8002b8034180000000000000000000000000000000000000000000000013fe695450a020140500a00e8a8caa0c8002b8034180000000000000000000000000000000000000000000000023fe49d450a020140500a00e8a8caa0c8002b803418"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "869d450a020140500a00e8a9caa0da002f802418869d450a020140500a00e8a9caa0da000f902818"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d450a020140500a00e8a9caa0d8002f803418"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S101.C080
