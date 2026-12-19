import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 155527 through 155536 of forest segment 75 (5 roots,
walk cost 170). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S075.C206
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "a93b41053d6e3202323051031487092b819e788c812b45e0784154512022140540a00d701454278012b8155001e162dc01112581a27429a329e2d0bdc248c864280b8303a432415041a023140560a00d30145427800ab81d0400000000000000000000000000000000000000000000000023fe415041a023140560a00d30105427800ab81d040"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "84150512022140560a00d70145437801ab81554084150512023140560a00d30145437801ab81d4407415051a023140560a00d30145437801ab81d040"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8415451a023140560a00d70145427001ab82701084154512022140560a00d70145437801ab815500"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S075.C206
