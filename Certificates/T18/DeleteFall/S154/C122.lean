import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 317296 through 317309 of forest segment 154 (7 roots,
walk cost 398). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S154.C122
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "1bfe49d4702020100540a82a00e9aa0b40055100a580000000000000000000000000000000000000000000000023fe49d4702020100540a82a00e9aa0940055100a58"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "849d4702020100540a8aa00edaa0b40057404a18849d4702020100540a8aa00edaa0b40055404a58849d4702020100540a8aa00edaa0b50055404258749d4702020100540a8aa00edaa0b40055100b58849d4702020100540a8aa00edaa0b50055004358"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d4702020100540a8aa00edaa0b50052501548"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "749d4702020100540a8aa00edaa0b50052101748"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S154.C122
