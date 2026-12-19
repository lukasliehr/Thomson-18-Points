import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 337874 through 337917 of forest segment 164 (10 roots,
walk cost 873). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S164.C189
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1bfe7190702120148500a8ab90496008290143055400000000000000000000000000000000000000000000000023fe7190702120148500a8ab10496008290143055400a3508cd5c48e024287b0f0500686096f3102d8a60e29f35d137190702120148500a8a990496008290143055400000000000000000000000000000000000000000000000023fe7190702120148420a8ab10496008290143055400000000000000000000000000000000000000000000000023fe3190702120148500a8ab90496008290143055400000000000000000000000000000000000000000000000023fe3190702120148500a8ab9009600829014305540"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77190702120148520a8ab9049e00929014305540"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "87190702121148520a8ab9049a008a005541b03087190702121148520a8ab8049a008a045541b03067190702120148520a8ab9049e009a9055004148"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "87190702120148520a8ab9549a0092010510b43087190702120148520a8ab9549a8002112510a038"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "77190702120148520a8ab9049a809290a0305540"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "77190702120148520a8ab9549a009280a010943877190702120148520a8ab9549a809280a0108438"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "77190702120148520a8ab8149a808291a0345440"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S164.C189
