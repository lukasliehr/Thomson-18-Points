import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 343686 through 343686 of forest segment 167 (1 roots,
walk cost 166). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S167.C034
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1bfe69d430a020100500aa0200f8aa09c00aac01f401ea61d23441d16acc42802242a293bcd06adc519180089edc7a69d430a020100500aa0200f8aa09c002ac01f40000000000000000000000000000000000000000000000001bfe69d430a020100500aa0200ecaa09c00aac01f401ec7096454131434e53002342a2f341ab49ca32300e089ee87a69d430a020100500aa0200ecaa09c002ac01f401427b0605a62881da1714c449de32b971520c1101b02315fc19699430a020100500aa0200f8aa09c00aac01f401427b0605a62881da1714c449de32b971520c1101b023160819699430a020100500aa0200ecaa09c00aac01f40"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d430a020100500aa0200fcaa09c00aac01f50"⟩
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
end Thomson18.Deletion.Images.Fall.S167.C034
