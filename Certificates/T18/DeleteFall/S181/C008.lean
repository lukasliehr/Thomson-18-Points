import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 370931 through 370931 of forest segment 181 (1 roots,
walk cost 444). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S181.C008
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "13fe69dc00a028140400601e9511540d2802b0021180000000000000000000000000000000000000000000000017fe69dc00a028140400601e95115405a802b0021180000000000000000000000000000000000000000000000023fe69dc00a028140400601e9505540d2802b0021180000000000000000000000000000000000000000000000023fe69dc00a028140400601e15055405a802b0021180000000000000000000000000000000000000000000000023fe69dc00a028140400601c9511540d2802b0021180000000000000000000000000000000000000000000000023fe69dc00a028140400601c95115405a802b00211812f144cd438f00a8a302c8c7220a600468ad2d2848f38cfb55b29dc10a028140400601e9514540d2802b0021180000000000000000000000000000000000000000000000017fe29dc10a028140400601e95145405a802b0021180000000000000000000000000000000000000000000000023fe29dc10a028100400601e9514540d2802b002118"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669dc10a028140400e01e9515540da802b002118"⟩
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
end Thomson18.Deletion.Images.Fall.S181.C008
