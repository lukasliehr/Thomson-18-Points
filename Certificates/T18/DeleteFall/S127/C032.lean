import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 261087 through 261093 of forest segment 127 (3 roots,
walk cost 219). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S127.C032
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1bfe6954302122140540a00f2a8ca80a50013905018000000000000000000000000000000000000000000000001bfe6944302122140540a00f2a8ca80a500139050180000000000000000000000000000000000000000000000023fe6944302122140540a00f2a8ca80a400139050180000000000000000000000000000000000000000000000023fe6944302122140540a00f2a8ca802400139050180000000000000000000000000000000000000000000000023fe6944302122140540a00f2a0ca80a40013905018"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "86954302102140540a00fa88ca80ad012a40179086954302122140540a00faa8ca802f0148100790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "76954302122140540a00faa8ca80a50017905018"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S127.C032
