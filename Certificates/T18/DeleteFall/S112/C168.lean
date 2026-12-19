import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 230039 through 230044 of forest segment 112 (2 roots,
walk cost 235). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C168
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "143594e202089641af899c11988129df1429a27260c02ced01d69d4302020140500a00ea89ca803e000f800c180000000000000000000000000000000000000000000000023fe69d4302020140500a00ea898a803e000f800c180e26a4a018506731eb8aa04184a77988272628681705302e46569d4302020140500a00caa9ca80ae000f800c180000000000000000000000000000000000000000000000017fe69d4302020140500a00caa9ca803e000f800c1810379940110e9741ab89581199e72848d4452e12a0b031d04cf69d4302020140500a00caa98a80ae000f800c1816f29d318398a310230204d62e0a02628689c77988128d6e4ae69d4302020140500a00caa98a803e000f800c18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d4302020140500a00eaa9caa0be000f800c18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869d4302120140500a00eaa9caa005c109115508"⟩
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
end Thomson18.Deletion.Images.Fall.S112.C168
