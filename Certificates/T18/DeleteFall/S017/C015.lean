import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 36634 through 36692 of forest segment 17 (12 roots,
walk cost 738). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S017.C015
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "23fe29dc302020100500a80a0074aa155013a0017c0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669dc30a020100500a80a0074aa155413a0017c8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "869dc302020100500a80a0074aa155417e0007c8869dc302020100500a80a0074aa155417a0017c8869dc302020100500a80a0074aa155417a8015c8869dc30a020100500a80a0074aa155413a8015c8"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "669dc30a120100500a80a0074aa155400bc11d08869dc302020100500a80a0074aa155417c000fc8"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨5,hex% "869dc30a120100500a80a0074aa155411a0017c8869dc30a120100500a80a0074aa155411a8015c8769dc302120100500a80a0074aa155400fc15c08869dc30a120100500a80a0074aa155400fc11c08769dc302120100500a80a0074aa155400bc15d08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S017.C015
