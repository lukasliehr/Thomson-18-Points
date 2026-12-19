import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 271639 through 271639 of forest segment 132 (1 roots,
walk cost 177). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S132.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1bfe495430a122150540a00caa8d00a2a1007801c081027a8c0185277322b69604285e71988e4c50d10170533dbd12495430a122150540a00c2a8d00a2a1007801c080000000000000000000000000000000000000000000000023fe495430a122150540200c2a8d00a2a1007801c08142698236016982227795c429c617ad314188e101906ab620c1495430a122150140a00c2a8d00a2a100f801c080000000000000000000000000000000000000000000000023fe495430a122150140200c2a8d00a2a100f801c08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495430a122150540a00caa8d00b2a100f811c08"⟩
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
end Thomson18.Deletion.Images.Fall.S132.C012
