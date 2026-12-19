import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 93414 through 93425 of forest segment 45 (7 roots,
walk cost 611). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S045.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "23fe791c112120108500840a85590142a84a800aaa0044585a570cc063cf14a20a204cb69de0188a9641517224adc1711c112020100500840a8559414aa85aa002aa00000000000000000000000000000000000000000000000023fe311c112020108500840a855d4142a85aa002a80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "4711c112020108500a40a855d414aa85ea002aa0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "8791c112120108500a40a855d414aa85a8002aa06791c112120108500a40a855d014aa85a800aaa08791c112120108500a40a855c054aa85a804aa20"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "8711c112120108500a40a855c014aa85e804aaa07711c112120108500a40a855c054aa85e804aa20"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "1711c112120108500a40a855d054aa85e800aa20"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S045.C004
