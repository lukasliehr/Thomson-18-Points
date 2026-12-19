import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 144268 through 144285 of forest segment 70 (6 roots,
walk cost 368). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S070.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "17fe41d470a220140540a00d70141422a010f8485100000000000000000000000000000000000000000000000023fe41d470a220140540200d70141422a010f8485100000000000000000000000000000000000000000000000013fe415470a220140540a00d70141422a012786841018b0bc916c10a388c01a4ae629c05c608124e50b46679373031415450a221140540a00d70141436a012c000f8806859620110e962a0e699e16942419de64412272a2b0326d918415450a221140540a00d70141436a012c000b880000000000000000000000000000000000000000000000023fe415450a221140540a00d70141436a012c0007881272402d7310b1a80613cb10384b629068a6040bce36960a475415450a221140540a00d70141422a012b868510142815a01852679dcc42e240bce56905148cc870170530e10d4415450a221140540a00d70141422a012b828510"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "841d070a221140540a00d60141436a812f855040841d070a221140540a00d70141436a812f815040"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "741d470a221140540a00d70141436a812c000f88841d470a221140540a00d701414268012f829510841d470a221140540a00d70141422a012f868510"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "641d470a220140540a00d70141422a013f868510"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S070.C002
