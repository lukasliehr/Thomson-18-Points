import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 308864 through 308865 of forest segment 150 (2 roots,
walk cost 429). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S150.C024
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "13fe699c50a120100500a8aa00f0822d4001f4055202280c1437a5c268185390cb8b9693940d540612098879af7429699850a120100500a8aa00f0822d4001f4055200000000000000000000000000000000000000000000000013fe299c50a120100500a8aa00f4822d4001f405520145724022056661e2f6a2032848f19d31708c882c0c53761839299850a120100500a8aa00f4822d4001f405520169790411a1478998e815a038de409629829061396d60077160299810a120100500a8aa00f4822d4001f405520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7699c50a120100500a8aa00f4822d4011f405520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8699c50a121108500a8aa00f4aa2d40007410608"⟩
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
end Thomson18.Deletion.Images.Fall.S150.C024
