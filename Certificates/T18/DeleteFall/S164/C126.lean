import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 337499 through 337515 of forest segment 164 (5 roots,
walk cost 396). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S164.C126
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "22e4408601c6d4b1eb115418b8b0418813bd4c1352302dcf868719050a021148520a8ab0549d0089005810482822e4408601c6d4b1eb115418b8b0418813bd4c1352302dd0068719050a021148520a88b0549d008d005810482822e3c08c0186d42dea115218b8b0430c409dea1352302c6954c719050a02114852088ab0549d0089005810482822e4408601c6d4b1eb115418b8b0418813bd4c1352302dcfc68719050a021148120a8ab0549d008d005810482818403546405251b97113e0720446744ad4ac0c440e353f72c417190508021148120a8ab1549d008d00581048281a62b8511ac0c0c0ef2250a6188e8a140104b078d6d3a71041e319050a021148520a8ab8549d008900581048280000000000000000000000000000000000000000000000023fe3190508021148520a8aa9549d008900581048280000000000000000000000000000000000000000000000023fe3190508021148120a8aa9549d008d00581048281e18380b129113b0cd490a343e2e2198a1a4e50880b837778623190502021148520a8ab8049a00830455402e30"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8719050a021148520a8ab9549d008d00181058288719050a021148520a8ab9549d008d0050201838"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7719050a021148520a8ab9549d008d0058104828"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "67190502021148520a8ab8049a0083045540be3087190502021148520a8ab8149e00830454403e30"⟩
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
end Thomson18.Deletion.Images.Fall.S164.C126
