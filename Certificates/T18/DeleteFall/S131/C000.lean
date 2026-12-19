import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 268319 through 268446 of forest segment 131 (19 roots,
walk cost 1150). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S131.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "22b1a1b05388c014460a4ef8b00a6a20b13824325e519d45869495c30a021150540a00c2a8d8092a802c000b88000000000000000000000000000000000000000000000001bfe495c10a021150540a00c2a8d8092a812c000b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨7,hex% "8491c10a120158540a00c2a8d8492a85a801178084918102120158560a40c2a8d8492a85a80555008495c30a023150540a00c2a8d8492a012d000b888491c10a023150560a00c2a8d8492a05a8010b888491c10a023150540a00c2a8d8492a05a8010f888491c10a123150540a00c2a8d8492a05a8010f8084918102122158560a40c2a8d8492a05a8055500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6491c10a120150540a00c2a8d8492a85a8011f80"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7491c10a121150540a00c2a8d8492a85a8010f80"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨8,hex% "8495c302020150540a00c2a8d8492a802f8174087495c30a020150540a00c2a8d8492a802f8134087495c30a020150540a00c2a8d8492a802b8135088495c10a020150540a00c2a8d8492a81b8001f887495c10a020150540a00c2a8d8492a81b4002f888495c10a020150540a00c2a8d8492a81b5002b888495c10a021150540a00c2a8d8492a81a4002f888491c10a021150560a00c2a8d8492a85a8010b88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7495c30a021150540a00c2a8d8492a812c000f88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "8495c30a020150540a00c2a8d8492a813d000b88"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 19 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S131.C000
