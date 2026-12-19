import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 173839 through 173840 of forest segment 84 (2 roots,
walk cost 609). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S084.C034
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "13fe69d4302120140500a00e82980a15421178454200000000000000000000000000000000000000000000000013fe69d4302120140500a00e82940a15421178454200000000000000000000000000000000000000000000000023fe69d4302120140500a00e82840a15421178454200000000000000000000000000000000000000000000000023fe69d4302120140500a00e02840a154211784542010c50465310eb6c5d078920310653c10f0c52b629a2701ca11d6954302120140500a00e82940a15421178454200000000000000000000000000000000000000000000000023fe6954302120140500a00e82840a15421178454200000000000000000000000000000000000000000000000017fe49d4302120140500a00e829c0a1542117845420082895a70a00e1bd504b166790c8688251a980744f05a51aca649d4302120140500a00e828c0a15421178454200000000000000000000000000000000000000000000000023fe49d4302120140500a00e828c0215421178454200000000000000000000000000000000000000000000000023fe49d4302120140500a00e820c0a15421178454200000000000000000000000000000000000000000000000023fe49d4302120140500a00e808c0a15421178454200000000000000000000000000000000000000000000000023fe49d4302120140500a00e028c0a1542117845420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "169d4302120148500a00e829c0a1542157845420"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4302120148500a00e829c021542157845520"⟩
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
end Thomson18.Deletion.Images.Fall.S084.C034
