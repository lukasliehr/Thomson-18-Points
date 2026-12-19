import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 171549 through 171569 of forest segment 83 (5 roots,
walk cost 685). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S083.C194
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "2b78da71300e244b032548311e86aa011018329dcb8a5a39574918102220140520a40e8290aa35405aa0155001a222e077222960ca03282f4b40b89dc2429832bcd00912e4e44918102220140420a40e8290aa37404aa8155000000000000000000000000000000000000000000000000023fe4918102220140420a40e8290aa35405a88155000000000000000000000000000000000000000000000000023fe4908102220140420a40e8290aa37404aa855500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74918102220140520a40e8294aa37405aa855500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "8491c10a221140520a40e8294aa27005aa8268107491c102220140500a40e8294aa37405aa8155807491c102220140520a40e8294aa37405aa815500"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6491c10a221140520a00e8294aa37405a1002b88"⟩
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
end Thomson18.Deletion.Images.Fall.S083.C194
