import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 206011 through 206011 of forest segment 100 (1 roots,
walk cost 190). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C234
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "18b32131741aa394611100f6280b4c6086b8ef308a3204d0d8e29dc10a020140500a00e8a94aa0d0003a1017800000000000000000000000000000000000000000000000023fe29dc10a020140500a00e8a942a0d0003a1017800000000000000000000000000000000000000000000000023fe29dc10a020140500a00e8a14aa0d0003a1017800000000000000000000000000000000000000000000000023fe29dc108020140500a00e8a94aa0d8003a1017800000000000000000000000000000000000000000000000023fe29dc108020140500a00e8a94aa0d0003a1017800000000000000000000000000000000000000000000000023fe29dc102020140500a00e8a94aa0d8003a101780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669dc50a020140500a00e8a94aa0d8003a101788"⟩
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
end Thomson18.Deletion.Images.Fall.S100.C234
