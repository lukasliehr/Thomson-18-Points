import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 165904 through 165905 of forest segment 81 (2 roots,
walk cost 382). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S081.C007
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1cd5a1507c4ec1180508c8953171821ed0392620447197cfc14695c31a021140500a00e82902a354202b8025081ac0bcd182dc74a0821940a62dc98c1403990d11464784a344d695c31a020140500a00e82902a354200b8035080000000000000000000000000000000000000000000000023fe695c31a020140500a00e02902a354200b803508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6695c31a021140500a00e82942a354202b812508"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6695c31a020140500a00e82942a354202b813508"⟩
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
end Thomson18.Deletion.Images.Fall.S081.C007
