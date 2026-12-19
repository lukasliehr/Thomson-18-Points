import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 198823 through 198852 of forest segment 97 (8 roots,
walk cost 856). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S097.C010
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "17fe69d440a020100500800e8a9007b2a80aa8195800000000000000000000000000000000000000000000000023fe69d440a020100500800a8a9007b2a80aa819580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "769d450a021100500800e8a9007f2a80aa0187888699450a020100500800e8a9007f2a859580aa888699450a020100500800e8a9007f2a85bc000f887699450a021100500800e8a9007f2a858780aa08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d450a021100500800e8a9007f2a81aa010788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "869d4502020108500800e8a9007f2a81aa015780669d450a020100500800e8a9007f2a81aa011788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "669d450a020100500800e8a9007f2a80aa819588"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S097.C010
