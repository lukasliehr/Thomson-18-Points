import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 210320 through 210326 of forest segment 102 (3 roots,
walk cost 316). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S102.C021
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "472922953d6e1b40643030681483092b60e047b8f1096bf0564990502020148540a40a8a80aa26095aa04558012e0058a141113b4c478cab428703340c8a4e50904b73cba07d4990502020148440a40e8a80aa36091aa0555000000000000000000000000000000000000000000000000017fe4990502020148440a40e8a80aa32095aa04558014c081c914071234a75a0cf4280d340716088129d2b7b9578734990502020148440a40e8a80aa26095aa0455800000000000000000000000000000000000000000000000017fe4990502020148440a40e8a80aa260958a0455800000000000000000000000000000000000000000000000023fe4990502020148440a40e8a80aa260952a0455801853b870429e4881a1588c93b12e2c46a02de1821a2218d25284990502020148440a40e8a80a826095aa0455800000000000000000000000000000000000000000000000023fe4980502020148540a40a8a80aa26095aa04558002029d4c22e3043cc34b84d4a0c20314d19dc57ac818c032dc04980502020148440a40e8a80aa26095aa0455801c95b007309a38920a415e1394314b9e480d8b1190a035ed5024890502020148540a40a8a80aa26095aa04558008b309e82b4310406a624ee419a050e041302f5c4ae49f3a5024890502020148440a40e8a80aa26095aa045580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "64990502020148540a40e8a80aa36095aa055580"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "84990502020140540a40e8a80aa36095aa85558084990508021148560a40e8a80aa36095aa055020"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S102.C021
