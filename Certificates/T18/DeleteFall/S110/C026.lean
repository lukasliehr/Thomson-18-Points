import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 226052 through 226052 of forest segment 110 (1 roots,
walk cost 190). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S110.C026
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "8c6c4234814559a07721e2714237c0e958886445806a97c03869dc10a020140500a00e2a84aa0d40118101f800000000000000000000000000000000000000000000000023fe69dc10a020140500a00e2a84aa0d40118101d800c71448c695c1782034292b714e95b00208e115348f41966c5269dc10a020140500a00caa90aa0d40118101f80000000000000000000000000000000000000000000000001ffe69dc10a020140100a00caa90aa0d40118101f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669dc10a020140500a00eaa94aa0d40118101f88"⟩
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
end Thomson18.Deletion.Images.Fall.S110.C026
