import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 242453 through 242459 of forest segment 118 (4 roots,
walk cost 492). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S118.C053
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "e2844a3401c16998a5a5e473c293946412e2668190429fe07569d4302022140540a00eaa80a8222102b8154080e27c4a3401c16998a5a604705e93946412e2668190429f003a6954302022140540a00eaa80a8322102b8154080000000000000000000000000000000000000000000000023fe6954302022140540a00eaa80a8222102b8154081496442f71da8809601948671d8b4bcb18214010466692fc41849d4302022140540a00eaa80a8322102b8154080000000000000000000000000000000000000000000000017fe29d4302022140540a00eaa80a8322102b8154080000000000000000000000000000000000000000000000023fe29d4302022140540a00eaa80a8222102b8154080000000000000000000000000000000000000000000000023fe2954302022140540a00eaa80a8322102b8154080000000000000000000000000000000000000000000000023fe09d4302022140540a00eaa80a8322102b815408"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d4302022140540a00eaa80a8322102b817508"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "869d4302022140540a00eaa80a8322102f817408869d430a023140560a00eaa80a83221129000b88869d430a023140560a00ea080a8322112b80aa40"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S118.C053
