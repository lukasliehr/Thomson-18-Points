import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 94323 through 94325 of forest segment 46 (2 roots,
walk cost 657). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S046.C020
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "13fe7118112120108520a40a85590527000aa217500000000000000000000000000000000000000000000000001bfe7118112020108520a40a855c0527c00aa211d0004c72c8601c684b5f10aa05204af341c23a14c035311acbb8417118112020108520a40a85590527c00aa211d001e221d6d8a20950ca07182c5a623601a7429c22bcd0091b8cc17118112020108520a40a85580527c00aa211d001315300d1386f240ab404c78190a6388f88c0129d2b135b8cc17118112020108520a40885590527c00aa211d000000000000000000000000000000000000000000000000023fe7118112020108520a40885580527c00aa211d000000000000000000000000000000000000000000000000023fe3118112020108520a40a855c0527c00aa211d000000000000000000000000000000000000000000000000023fe3118112020108520a40a85550527c00aa211d00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "17118112120108520a40a855d0527000aa217d10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "77118112120108520a40a855d0527c00aa211d10"⟩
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
end Thomson18.Deletion.Images.Fall.S046.C020
