import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 319389 through 319391 of forest segment 155 (3 roots,
walk cost 285). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S155.C079
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "23fe4954702022100540282a00e8a8252107d000b40000000000000000000000000000000000000000000000001ffe4954702022100500a82a00e8a83521174000b480000000000000000000000000000000000000000000000023fe4954302020100540a8aa00e8a83521174000b480000000000000000000000000000000000000000000000023fe4954302000100540a8aa00e8a8352117c000f40"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "84954702022100540a8aa00e8a8352117e000748"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "14954702022100540a8aa00e8a8352117c000f48"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74954702022100540a8aa00e8a8352117d000b48"⟩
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
end Thomson18.Deletion.Images.Fall.S155.C079
