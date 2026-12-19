import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 205803 through 205807 of forest segment 100 (3 roots,
walk cost 311). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C185
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "167134a340181899ca825e438c257262412e066818f42b7bc7569dc10a021140500a00e8a84aa01540859184080a6589cc3c43003c6a2212d520cd031e40897088cae49ed3ccd69dc10a021140500a00e8a84aa01540851184080000000000000000000000000000000000000000000000023fe69dc10a021140500200e8a84aa0154085918408"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869dc50a020140520a00e8a94aa0554181911500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669dc502020140520a00e8a94aa0554181915500"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "569dc50a021140500a00e8a94aa0554085918408"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S100.C185
