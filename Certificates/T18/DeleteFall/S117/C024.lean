import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239653 through 239656 of forest segment 117 (3 roots,
walk cost 221). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S117.C024
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1bfe69d4302020140540a00eaa8caa0ac0007900a18000000000000000000000000000000000000000000000001bfe69d4302020140540a00eaa0caa0ac0007900a18000000000000000000000000000000000000000000000001bfe69d4302020140540a00eaa0caa03c0007900a181071160e6bcc90a80b1b0910354c58886446097046f394ee10c69d4302020140540a00eaa08aa0ac0007900a181071160e6bcc90a80b1b0910354c58886446097046f394ed90c69d4302020140540a00eaa08aa03c0007900a18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869d4302020140540a00eaa8caa0b4005d100b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4302020140540a00eaa8caa0bc0017900a18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "869d4302020140540a00eaa8caa0bd0017801218"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S117.C024
