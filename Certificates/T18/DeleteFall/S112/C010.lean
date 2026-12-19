import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 229452 through 229452 of forest segment 112 (1 roots,
walk cost 168). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C010
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1bfe69d410a020140500a00eaa9c8205d0055200790000000000000000000000000000000000000000000000001bfe69d410a020140500a00eaa9c8005d00552007900000000000000000000000000000000000000000000000023fe69d410a020140500a00caa9c800d700552007800822a22a1ac0c0b4ee341e9688243214c038a37c5703a75210169d410a020140500a00caa9c8005d0055200790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d410a020140500a00eaa9c820df0055200790"⟩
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
end Thomson18.Deletion.Images.Fall.S112.C010
