import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 319076 through 319193 of forest segment 155 (10 roots,
walk cost 466). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S155.C041
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "8495470a022100540a8aa00e8a824212a4113f408495470a023100560a8aa00e8a824212a4112b407491450a023100560a8aa40e8a824212a415aa40849d470a023100560a8aa00e8a82421284112b40869d450a022100540a8aa00e8a830211ba001748"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74954702122108540a8aa00e8a824212a4115740"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "84994502122100540a8aa00e8a834215a8015f4084954702122108540a8aa00e8a834212a01157408495470a122100540a8aa00e8a834212a0111f407491450a023100560a8aa40e8a834212a015aa40"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S155.C041
