import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 121492 through 121552 of forest segment 59 (11 roots,
walk cost 206). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S059.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨10,hex% "8699450a021140540800e00f45432a858500ab888699450a021140540800e00f45432a858400af888699450a021140540800e00f45432a85a4002f888699450a021140560840e00f45432a858280aa088699450a021140560840e00f45432a858080aa888699450a021140540840a00f45432a85aa8105c086994502020140540840e00f45432a85aa81558086994502020148540840e00f45432a85aa0155808699450a120140540800e00f45432a85a8011f8086994502120148540840e00f45432a85a8015580"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7699450a021140540800e00f45432a858580aa88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S059.C000
