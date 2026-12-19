import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 94001 through 94003 of forest segment 45 (2 roots,
walk cost 404). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S045.C033
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "23fe7958112020108520a0088559410aa80aa002aa00000000000000000000000000000000000000000000000023fe7958112020108500a40a8559400aa80aa002aa00000000000000000000000000000000000000000000000023fe7958112020108500a00a8559412aa80aa002aa00000000000000000000000000000000000000000000000023fe7958112020108500840a8559410aa80aa002aa00000000000000000000000000000000000000000000000023fe7958112020108420a00a8559410aa80aa002aa00e80262e63c701194b2142d6a14c02c857422610d270bee627f7918112020100520a4088559410aa81aa002aa00000000000000000000000000000000000000000000000023fe7918112020100420a40a8559410aa81aa002aa0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "47958112020108520a40a855d412aa81aa002aa0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "87958112020100520a40a855d552aa80aa818088"⟩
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
end Thomson18.Deletion.Images.Fall.S045.C033
