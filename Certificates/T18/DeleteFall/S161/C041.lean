import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 331463 through 331740 of forest segment 161 (14 roots,
walk cost 247). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S161.C041
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨8,hex% "8511810a021148520a0aa955dc122d011214a81085118102021148520a0aa955dc1225015614a81085118102021148520a0aa955dc1205055614a8108511810a021148520a0aa955dc1205055214a81085118102021148520a0aa955dc125505021554088511810a021148520a0aa955dc105504d01112188511810a021148520a0aa95548105505d214e0a087118202120148520a0aa955c4126a818115a028"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨5,hex% "75118102121148520a0aa955dc1268013c00b01885118102121148520a0aa955dc126801ac0094187511810a021148520a0aa955dc122c04a8111a1085118102021148520a0aa955dc12740116005a1885118102021148520a0aa955dc122d011614a810"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "85118102121148520a0aa955dc1268012c00b418"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 14 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S161.C041
