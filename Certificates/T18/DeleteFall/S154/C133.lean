import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 317335 through 317350 of forest segment 154 (6 roots,
walk cost 298). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S154.C133
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "1bfe49d4702100100540a8aa00eda8007a05c114808"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "749d4702120100540a8aa00edaa005a148105518749d4702120100540a8aa00e9a0005a15d129520749d470a120100540a8aa00e9a0005a11d129520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "649d4702120100540a8aa00e9a8085a155128520"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "749d4702120100540a8aa00edaa007a05c114808749d4702120100540a8aa00e9a0085a155129520"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S154.C133
