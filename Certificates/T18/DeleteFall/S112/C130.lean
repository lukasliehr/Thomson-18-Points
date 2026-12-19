import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 229957 through 229964 of forest segment 112 (4 roots,
walk cost 551). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C130
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "23fe69d4302020140500a00caa9c220bd00152017800c0611c71b4510c0af5a5484188d53c61101912b9693c2ec04869d4302020140500a00caa9c220b500152017900000000000000000000000000000000000000000000000023fe69d4302020140500a00caa98220bd00152017800ed131507a1c930c2402cb1031698384d42a27090cf28f8e55669d4302020140500a00caa98220b5001520179012e51c0878a0369225599812a5703846f8b1c22190a035d201a69d4302020140400a00eaa9c220b500152017900ed131507a1c930c2402cb1031698384d42a27090cf28f8e95669d4302020140400a00eaa98220b50015201790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d4302020140500a00eaa9c8a0be8054200b90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4302020140500a00eaa9ca20b50015205790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "869d4302020140500a00eaa9ca20b40015205f90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "669d4302020140500a00eaa9ca20bd0015201790"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S112.C130
