import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 237576 through 237686 of forest segment 116 (14 roots,
walk cost 813). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "669d4302020140540a00eaa88aa3009178001f88669d4302020140540a00eaa88aa300917a001788769d4302020140540a00eaa88aa300916a005788669d430a020140540a00eaa88aa300913a001788769d430a020140540a00eaa88aa300913e000788669d430a020140540a00eaa88aa3009138001f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "769d430a120140540a00eaa88aa300900f811c08769d4302020140540a00eaa88aa300917c000f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "669d4302120140540a00eaa88aa300900f815c08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "769d430a120140540a00eaa88aa300911e000788769d4302120140540a00eaa88aa300901f815808"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "669d4302120140540a00eaa88aa300915a001788"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "74990102120148540a40eaa88aa34095a8055580769d4302120140540a00eaa88aa300915e000788"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 14 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C002
