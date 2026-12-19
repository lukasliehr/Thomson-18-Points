import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 208574 through 208577 of forest segment 101 (3 roots,
walk cost 706). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S101.C143
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "13fe4910502020148540a40e8a842a36815aa04558022643c0a49601709a758d848a5c72846c5bc9050046437f7c2f4910502020148540a40e8a802a36815aa0455800af50d0601c905a591709a122203094ef3354c8a5c202fd3c624910502020148540a4068a842a36815aa0455800000000000000000000000000000000000000000000000017fe4910502020148440a40e8a842a36815aa045580090409a50b0111b92f59d46440866a8612bc40644ee5a47c4290910502020148540a40e8a842a36815aa045580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74990502020148560a40e8a842a36815aa055500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "64990502020148540a40e8a842a36815aa055580"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "84994502020148560a40e8a842a36815aa015500"⟩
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
end Thomson18.Deletion.Images.Fall.S101.C143
