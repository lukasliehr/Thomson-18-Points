import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 173824 through 173825 of forest segment 84 (2 roots,
walk cost 535). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S084.C028
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "82895a70a00e1bd504b166790c8688251a980744f05a538d6f69d4302120140500a00e028c0a1542117845420082895a70a00e1bd504b166790c8688251a980744f05a51aca649d4302120140500a00e828c0a15421178454200000000000000000000000000000000000000000000000023fe49d4302120140500a00e828c0215421178454200000000000000000000000000000000000000000000000023fe49d4302120140500a00e820c0a15421178454200000000000000000000000000000000000000000000000023fe49d4302120140500a00e808c0a15421178454200000000000000000000000000000000000000000000000023fe49d4302120140500a00e028c0a15421178454200c822d4f7418968ce0114310298b3a5cd440b113cc30911b8a629d4302120140500a00e82940a15421178454200000000000000000000000000000000000000000000000023fe29d4302120140500a00e82940815421178454200000000000000000000000000000000000000000000000023fe29d4302120140500a00e82940215421178454200000000000000000000000000000000000000000000000023fe29d4302120140500a00e82140a15421178454200000000000000000000000000000000000000000000000023fe29d4302120140500a00e80940a15421178454200000000000000000000000000000000000000000000000023fe2954302120140500a00e82940a1542117845420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "169d430a120140500a00e829c0a154211f845420"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d430a120140500a00e829c02154211f845520"⟩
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
end Thomson18.Deletion.Images.Fall.S084.C028
