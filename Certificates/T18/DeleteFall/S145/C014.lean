import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 297279 through 297279 of forest segment 145 (1 roots,
walk cost 22). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S145.C014
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "181e8203a3ff491430a122150140a00d3e0b4000fc20e001c080a35212e6ac440c6077b0c03146c5894f6b8818a209381f1492491430a122150140a00d360b4000fc20e001c48000000000000000000000000000000000000000181e8203a3ff491430a122050140a00d3e0b4000fc20e001c081aa298911b9817ae08480e2614ea8a4d01902e7b56040983dbe491430a122050140a00d360b4000fc20e001c48"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8491430a122150540a00d3e0b4008fc20e001c48"⟩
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
end Thomson18.Deletion.Images.Fall.S145.C014
