import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 407224 through 407425 of forest segment 198 (11 roots,
walk cost 352). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S198.C007
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "86994102028158500e850aa8ca10d5058011570076990102028158520e850aa8ca10d5058015550084990112028150520e850aa8da02c1855500aa1084990102028150520e850aa8da010855ab05550084990102028150520e850aa89a014855ab055500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "869dc312028150500e850aa80500901150301f28869dc312028150500e850aa80700901150301f2076998112128158500e850aa8b500a18540105510"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "769dc212028150500e850a280700b811a8401f20869dc212028150500e850a2803e0b811a8402830769dc312028150500e850aa803e0281160102838"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S198.C007
