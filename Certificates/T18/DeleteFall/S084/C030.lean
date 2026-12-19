import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 173827 through 173832 of forest segment 84 (3 roots,
walk cost 483). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S084.C030
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "18b1b9308a9a4280c20a0ef5b00e4c60a688253a1e41990601469d430a120140500a00e8298aa154201a001788047628a018526435f172e04204a333c4e49e0868171532d8c8069d430a120140500a00c8298aa154201a001788069885a81380f240ab530c77990a688838300129e2b7271088469c4302120140500a00e8298aa154204b8055080000000000000000000000000000000000000000000000023fe69c4302120140500a00e028caa154204b8055081c90b0b07aa2468102198eb4b1713b80a814226a064799b392969c4302120140500a00c8298aa154204b805508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "869d4302120140500a00e829c82154215f805520769d430a120140500a00e829caa154211a001788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d4302120140500a00e829caa154214b805508"⟩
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
end Thomson18.Deletion.Images.Fall.S084.C030
