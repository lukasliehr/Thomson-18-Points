import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 238142 through 238167 of forest segment 116 (10 roots,
walk cost 849). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C028
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1bfe6954302020140540a00ea88caa3402178000f880000000000000000000000000000000000000000000000007fe6954302020140500a00eaa04aa3402178000f881c80b0af82a29690e01984b4ad913b80a440a269861791dd17a6954302020140500a00ea884aa3402178000f88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7695430a020140540a00eaa8caa340213e0007887695430a020140540a00eaa8caa3402138001f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "76954302020140540a00eaa8caa340216a0057887695430a020140540a00eaa8caa340213a001788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "76954302020140540a00eaa8caa340217a001788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "76954302020140540a00eaa8caa3402178001f88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨4,hex% "7695430a120140540a00eaa8caa340200f811c0886954302120140540a00eaa8caa340210b81550886954302120140540a00eaa8caa340200b815d088695430a120140540a00eaa8caa340200b811d08"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C028
