import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 193324 through 193330 of forest segment 94 (3 roots,
walk cost 506). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S094.C032
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "8a31e2f4c10c1ac450342e6a980120d05a5cf244e508c6cc11495410a222140540a00e828ca825410ab8195000000000000000000000000000000000000000000000000017fe495410a222140540a00e8288a835410ab819500000000000000000000000000000000000000000000000001bfe495410a222140540a00e8288a815410ab819500120645a6095c478e0252167714e96bc238880c520c45c2ad828495410a222140540200e8288a835410ab819500000000000000000000000000000000000000000000000001bfe491410a222140540a00e8288a835410ab8195000c25c14008d896a227715e42b8233a5ed41891101505b03059c491410a222140540200e8288a835410ab819500000000000000000000000000000000000000000000000001bfe485410a222140540a00e8288a835410ab819500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6495410a223140540a00e828ca835410ab818508"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495410a222140540a00e828ca835410ab819508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8495410a222140540a00e828ca835410af819408"⟩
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
end Thomson18.Deletion.Images.Fall.S094.C032
