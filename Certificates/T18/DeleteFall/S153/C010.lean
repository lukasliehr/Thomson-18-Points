import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 313622 through 313633 of forest segment 153 (7 roots,
walk cost 488). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S153.C010
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1bfe495430a020100540a8aa00e4aa370013a0017481eb01a093c5ca688a3604885362938e086016e2848613ea9421495430a020100540a8aa00e4aa370003a0017481c51410179e2668163229894b971384a20354880c8f61b550224954302020100540a8aa00e4aa370013a00174822513d8772e06505202206d8a5cb035472898880c2f312b498c4954302020100540a8aa00e4aa370013a001740"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495470a020100540a8aa00e4aa3701138001f48"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495470a020100540a8aa00e4aa370113a001748"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨5,hex% "84954702120100540a8aa00e4aa370110b41550874954702020100540a8aa00e4aa370117c000f4874954702020100540a8aa00e4aa3701178001f4884954702020100540a8aa00e4aa370117a0017487495470a020100540a8aa00e4aa370113a401548"⟩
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
end Thomson18.Deletion.Images.Fall.S153.C010
