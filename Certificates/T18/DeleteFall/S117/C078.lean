import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239861 through 239861 of forest segment 117 (1 roots,
walk cost 100). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S117.C078
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "e142d20208ae33d906aa23090c8195c26be274ac0a832de00769d4302120140140a00eaa88aa0ad00178012180000000000000000000000000000000000000000000000023fe69d4302120140140a00eaa88aa08d00178012180e142d20208ae33d906aa23090c8195c26be274ac0a83263c0769d4302120140100a00eaa8caa0ad00178012180000000000000000000000000000000000000000000000023fe69d4302120140100a00eaa8caa08d001780121812a4340b60a21819e5391c349ca172d908bc662080a4352cc4569d4302120140100a00eaa8c2a0ad001780121820f520d16adc44946101c4c646095814f3b84d320a120dcbc6369d4302120100540a00eaa88aa02d001780121818d2c04e79a2158143221274b96c844e50880a78c8d4196f16f69d4302120100540a00ea888aa02d00178012180000000000000000000000000000000000000000000000023fe69d4300120100540a00eaa88aa02d0017801218"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d4302120140540a00eaa8caa0ad0017801218"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S117.C078
