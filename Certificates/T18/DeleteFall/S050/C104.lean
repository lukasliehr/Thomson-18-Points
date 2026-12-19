import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 103844 through 103850 of forest segment 50 (4 roots,
walk cost 921). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S050.C104
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "697858589200689c8518eb5a5e53b4038102262a267209b5917118112021108520a40a854c5526800a4112a080687856589200609a7499ca5a5e129da01c08262a267217ad097118112021108520a40a85455526800a4112a080000000000000000000000000000000000000000000000017fe3118112021108520ac0a854c5526800a4112a08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77118112021108520ac0a854d5526a00a4112e08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "87118312121108520ac0a854d0526a01a410aa2087118312121108520ac0a85495426a01a41602a0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "77118112021108520ac0a854d5526a00ac110e08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S050.C104
