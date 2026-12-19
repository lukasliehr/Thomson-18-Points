import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 229563 through 229614 of forest segment 112 (12 roots,
walk cost 593). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C034
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "ab609ed3c4d00a8092206e521a063e062096988c2e39684c0569d4302020140500a00eaa8caa015c120115508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d4302020140500a00eaa9caa0950152101788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869d4302020140500a00eaa9caa0950156100788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨6,hex% "869d4302020148500a40eaa9ca20950155801520869d4302020148500a00eaa9caa0950142805588869d4302020148500a00eaa9caa0950143805508869d4302020148500a00eaa9c820950157805520869d430a020148500a00eaa9c820950117805520869d430a020148500a00eaa9c0a0950117845420"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d4302020148500a40eaa9c0a0950155845420"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "769d4302020140500a00eaa9caa015c121115508869d430a020140500a00eaa9caa015c121111508769d4302020148500a40eaa9c820950155805520"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S112.C034
