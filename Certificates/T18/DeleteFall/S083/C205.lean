import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 171587 through 171594 of forest segment 83 (5 roots,
walk cost 575). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S083.C205
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "23fe495c10a221140500a00e8294a827400ab81850014b684a31112c444f0799c0310617a21149ca26a98b7021e877495410a221140500a00e8294a837400ab8185002083140950d6261daf885c41c48129d2b640cf70148136a6485495410a220140500a00e8284aa37400ab819500070685692280c144ef419c5340817a1aa60ca202e27727cc01d4954102220140500a40e8294aa37400aa8155000000000000000000000000000000000000000000000000017fe4954102220140500a40e8284aa37401aa8155001622390c89e0378141324ad5a4ee03225135430bd1021a168384954102220140500a40e8284aa37401aa0155801203398a88e0479501134eb5a4ee1340c8942f321432413b1574954102220140500a40e8284aa37401aa01550008f589a81b80c0c4b0499473120a6a1e11b0022c56e3a5b69964954102220140500a40e8284aa37401aa00558008a709850ac0d1c51049de63102f4355019440644ee5a455c834954102220140500a40e8284aa37400aa815580164135ea8262860cc029c2e4ada071e2c520451c0cf093555724954102220140500a40e8284aa37400aa81550008f589a81b80c0c4b0499473120a6a1e11b0022c56e3a5b59964954102220140500a40a8284aa37401aa8055802051a02c699c07912b889471c4e95b0812b80a819e26a2d9d144954102220140500a4068284aa37400aa8155801222c58871de6805401ac8d71d2b034458b148784703139542d4954102220140500a00e8284aa37401aa8155801c622447786008954c68d683a571190257019033c4d523099604950102220140500a00e8284aa37401aa8155800000000000000000000000000000000000000000000000023fe0954102220140500a40e8294aa37400aa815500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6495c102220140500a40e8294aa37401aa815580"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "6495c10a221140500a00e8294aa37400ab8185088495c10a221140520a40e8294aa27001aa8268107495c102220140520a40e8294aa37401aa815500"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6495c10a220140500a00e8294aa37400ab819508"⟩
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
end Thomson18.Deletion.Images.Fall.S083.C205
