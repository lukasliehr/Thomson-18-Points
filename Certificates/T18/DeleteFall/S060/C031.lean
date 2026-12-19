import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 123347 through 123347 of forest segment 60 (1 roots,
walk cost 57). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S060.C031
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1202c1ca320716918111d6f4380d3942c8a84b7992324212c8b491450a023140540000e00f45436a058500ab801644b9a30302f314f142a022050e6aa2278ca7341804ae34891491450a023140540000e00f45427a0585002b8808b040c72a0717a5ca609a1438e508e043298d5c52203fcddb7491450a023140540000e00f05436a058500ab80025040e64a16f1b9aa610510390628d245a9ac808e18bc135af491450a023140440000e00f45436a058500ab800ac0050721971789c3525b0400e50c1231358a8ac8673cda9c0091450a023140540000e00f45436a058500ab80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6491450a023140540800e00f45437a058500ab88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S060.C031
