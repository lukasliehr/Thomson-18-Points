import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 309083 through 309096 of forest segment 150 (7 roots,
walk cost 191). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S150.C044
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "1eb509b01b99101027424c54322a6a60f10c810196e29fb45c069dc700020100500a0aa00f0aa03d0017401218"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "869dc702020100500a8aa00f4aa0bd0007501418869dc702020100500a88200f4aa0be002ac00f50869dc702020100500a88200f4aa0bc002ac01f50869dc702020100500a88200f4aa0bd002ac01750669dc70a020100500a8aa00f4aa09d0017401218"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "769dc702020100500a8aa00f4aa0bd0017401218869dc702020100500a8a20074aa0bd0017500ac8"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S150.C044
