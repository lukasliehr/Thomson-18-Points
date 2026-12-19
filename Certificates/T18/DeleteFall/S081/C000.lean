import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 165889 through 165891 of forest segment 81 (3 roots,
walk cost 484). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S081.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "17fe695c11a020140500a00e02942a35421bc000f801c15a5917b507118650289060171535e272506204a780da3880695c11a020140500a00e02902a35421bc000f800000000000000000000000000000000000000000000000017fe695c11a020140500a00e02842a35421bc000f800000000000000000000000000000000000000000000000023fe695c11a020040500a00e80902a35421bc000f800000000000000000000000000000000000000000000000023fe695c11a020040500a00e02902a35421bc000f800000000000000000000000000000000000000000000000017fe495c11a020140500a00e02942a35421bc000f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6695c11a020140500a00e82942a35421bc000f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8695c11a020140500a00e82942a35421ba0017888695c11a020140500a00e82942a35421b8001f88"⟩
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
end Thomson18.Deletion.Images.Fall.S081.C000
