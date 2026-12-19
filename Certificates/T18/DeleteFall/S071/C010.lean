import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 146772 through 146778 of forest segment 71 (5 roots,
walk cost 286). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S071.C010
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "c980da1289485bd8e392200bcc4694e982071589ca602cf4064154302122148540a00d70141427a022c2057800c8611e1114e95b60e50e20095a433ce3441315384b6019a91b4154302022148540a00d70141427a022c211580126805a3209477adcc416200bce5690c988d1012d8a7033984d4154302022148540a00d70141427a022c2057800000000000000000000000000000000000000000000000023fe4154302020148540a00d70141427a022c21158018030e115a4a2685c7411ea634253c56050c8f489c834138c784154102122148540a00d70141427a022c205780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "6415430a122148540a00d70141427a022c31178084154302122140540a00d70141427a022c315f80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74154302122148540a00d70141427a022c315780"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "64154302122148540a40d70141427a022c31558084150302122148540a00d70141427a022c3157c0"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S071.C010
