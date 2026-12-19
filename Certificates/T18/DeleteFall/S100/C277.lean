import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 206743 through 206744 of forest segment 100 (2 roots,
walk cost 263). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C277
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "1bfe6994502120140500a40e8a84aa2d400558140880000000000000000000000000000000000000000000000023fe6994502120140500a40a8a84aa2d400558140880000000000000000000000000000000000000000000000023fe6994502020148500a40a8a84aa2d400558140880000000000000000000000000000000000000000000000013fe6984502120148500a40c8a98aa254005581408822d51c0c315c478e0958901894e98306f205cb520c2035bdd876984502120148500840e8a98aa254005581408822d51c0c315c478e0958901894e98306f205cb520c2037d0a5b6984502120148500840e8a98a825400558140880000000000000000000000000000000000000000000000023fe6984502120140400a40e8a98aa2d400558140880000000000000000000000000000000000000000000000023fe6984502120108500a40e8a98aa254005581408822d51c0c315c478e0958901894e98306f205cb520c2035bd9876984502020148500840e8a98aa2d4005581408822d51c0c315c478e0958901894e98306f205cb520c2037d065b6984502020148500840e8a98a82d40055814088000000000000000000000000000000000000000000000001bfe2994502120140500a40e8a94aa2d400558140880000000000000000000000000000000000000000000000023fe2994502120140500a40e8a94aa25400558140880000000000000000000000000000000000000000000000023fe2194502120140500a40e8a94aa2d40055814088"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "86994502120148520a40e8a9c822d40155005520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "56994502120148500a40e8a9caa2d40055814088"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S100.C277
