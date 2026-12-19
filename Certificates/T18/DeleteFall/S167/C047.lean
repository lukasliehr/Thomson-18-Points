import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 343931 through 343936 of forest segment 167 (4 roots,
walk cost 338). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S167.C047
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1c66122f5b4a70a009128706819153d62219104b8233952345569d430a120100540aa0200e8aa007201c10aac00000000000000000000000000000000000000000000000023fe69d430a120100540a80200e8aa007201c10aac01c66122f5b4a70a009128706819153d62219104b82339524855695430a120100540aa0200ecaa007201c10aac00000000000000000000000000000000000000000000000023fe695430a120100540aa0200ecaa007201c10aa400000000000000000000000000000000000000000000000023fe695430a120100540aa0200eca8007201c10aac0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "869d4302120100540aaaa00ecaa007a11c115008769d4302120100540aaaa00ecaa007a01c115808"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d430a120100540aa0200ecaa007a11c10aac0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d43021201005402aaa00eca2007a15c101530"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S167.C047
