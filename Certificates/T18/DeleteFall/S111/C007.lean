import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 228154 through 228160 of forest segment 111 (4 roots,
walk cost 353). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S111.C007
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "c180dc52280f144ed5a18933d0d2046a008b162dc7827d9cb76994102120148500a40e2a84aa25400558140880ee031487a62268cc40acb0481703b84d53225090c81bd518666994102120140500a40eaa84aa2d400558140882112184f721a960d60504a78458b49ca34280e0bccd1138d0a26994102120140500a40e2a84aa2d400558140882303a40b511e5719a1609038c12728d8b705e6428022356246b6994102020148500a40eaa84aa2d400558140880000000000000000000000000000000000000000000000023fe6984102120148500840eaa98aa25400558140880000000000000000000000000000000000000000000000023fe6984102020148500840eaa98aa2d40055814088"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "86994102120148520a40eaa9c822d4015500552076994102020140520a00eaa9caa2d40155010b9086994102120140520a00eaa9caa2d40155010b80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "66994102120148500a40eaa9caa2d40055814088"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S111.C007
