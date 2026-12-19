import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 327773 through 327773 of forest segment 160 (1 roots,
walk cost 125). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S160.C010
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "4e4188b4c0710302d794ea42870219805bc2e1353129e9043b1118312120148500a8aa854dc020085a11455100000000000000000000000000000000000000000000000023fe1118312120148500a8aa854dc020085a11415100000000000000000000000000000000000000000000000023fe1108312120148500a8aa854dc020085a1145510"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "65118312120148520a8aa854dc120085a1145510"⟩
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
end Thomson18.Deletion.Images.Fall.S160.C010
