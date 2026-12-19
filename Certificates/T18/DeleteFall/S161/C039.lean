import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 331448 through 331456 of forest segment 161 (5 roots,
walk cost 318). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S161.C039
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "17fe3118202120148520a0aa955d4126800b500901802228dca444f0325a07b08b5206d2880c32d27785d0892f19573118202120148520a0aa95554126800b50090181a789922405e070e0c2296579527890226ae0e00ccc5231bca43118202120148420a0aa955d4126800b5009018"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77118302120148520a0aa955d4122a81a1148018"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "67118302120148520a0aa955d4126801b5009018"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "77158302121148520a0aa905d41268019410554087158302120148520a0aa955d41268019411050887158302120148520a0aa955d412680090119508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S161.C039
