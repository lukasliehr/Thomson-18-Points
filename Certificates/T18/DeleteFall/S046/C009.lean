import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 94230 through 94292 of forest segment 46 (4 roots,
walk cost 147). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S046.C009
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "13fe6118312120108520a40a854d41268002aa19510"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "87118112120108520a40a855c0522a04aa25ad1087118112020108520a40a855d5526a010b00ad1887118312120108520a40a855d41278002aa1351077118312120108520a40a855d41268002aa1b510"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S046.C009
