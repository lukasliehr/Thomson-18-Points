import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 123032 through 123033 of forest segment 60 (2 roots,
walk cost 254). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S060.C003
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "17fe499450a122148140800e00f05436a05a80017800000000000000000000000000000000000000000000000017fe491450a122148140800e00f45436a05a80017800000000000000000000000000000000000000000000000023fe491450a122148140800e00f05436a05a80017800000000000000000000000000000000000000000000000023fe491450a120148140800e00f45436a05a8001780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "84994502122140540800e00f45436a05a8015f80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7499450a122148540800e00f45436a05a8011780"⟩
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
end Thomson18.Deletion.Images.Fall.S060.C003
