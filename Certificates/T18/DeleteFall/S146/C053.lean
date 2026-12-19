import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 300735 through 300747 of forest segment 146 (2 roots,
walk cost 176). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S146.C053
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "23fe495430a022150540200d140278252200f820e100000000000000000000000000000000000000000000000023fe495430a022150540200d140078252200fa22e000000000000000000000000000000000000000000000000023fe495430a022050140a00d178270254000f801c280000000000000000000000000000000000000000000000023fe495430a020150540a00d140278252200f820e10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "4495430a022150540a00d978270254200f801c28"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6495430a022150540a00d150278252200fa22e10"⟩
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
end Thomson18.Deletion.Images.Fall.S146.C053
