import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 317240 through 317280 of forest segment 154 (15 roots,
walk cost 398). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S154.C113
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "749d4702020100540a8aa00edaa0a50128105750749d4702020100540a8aa00edaa0a52128105550849d4702020100540a8aa00edaa03e0160100f50849d4702020100540a8aa00edaa03c0160101f50849d470a020100540a8aa00edaa09d0012501548749d470a020100540a8aa00edaa09d0015500258"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d4702020100540a8aa00edaa0ad0128101750"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨7,hex% "749d4702020100540a88200edaa0bd002ac01750849d4702020100540a88200edaa0b5002ac05750849d4702020100540a8aa00eda80be0205200f50849d4702020100540a8aa00eda80bc0205201f50849d4702020100540a8aa00eda80bd0205201750849d4702020100540a8aa00eda80b50205205750749d4702020100540a8aa00edaa0ac0128101f50"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "849d4702020100540a88200edaa0bc002ac01f50"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 15 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S154.C113
