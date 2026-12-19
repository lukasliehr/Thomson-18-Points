import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 370512 through 370544 of forest segment 180 (7 roots,
walk cost 311). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S180.C016
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1bfe495450a029140400e01e95145437020ab018108000000000000000000000000000000000000000000000001bfe495450a029140400e01e95145436020ab018108000000000000000000000000000000000000000000000001bfe495450a029140400e01c95145437020ab0181080ad43c6b64091038460a4ea429c682d8013c248a5a519c05874495450a029140400e01c95145436020ab018108000000000000000000000000000000000000000000000001bfe495440a029140400e01e95145437020ab018108"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7495450a029140420e01e95145437001ab0240507495450a029140400e01e95145437020ab018508"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "7490c50a029140420e01e95145417005ab05c0108495470a028140400e01e951454370013f0240507495450a028140400e01e95145437021b0003f087495450a029140420e01e95145427001ab026050"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74918502029140420e01e95145437005ab055400"⟩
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
end Thomson18.Deletion.Images.Fall.S180.C016
