import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 104469 through 104469 of forest segment 51 (1 roots,
walk cost 197). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S051.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "10049a2b795c468ce25303068169389837c4ae520c40c1c0c3a5158312120108500ac0a85488544084aa20d51012f690253ad101446e601463220478d418a560638a76893b4ef5158312120108500a80a854c850c084aa0495100000000000000000000000000000000000000000000000023fe1158312120108500ac0a85488544084aa20d510"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "65158312120108500ac0a854c854c084aa24d510"⟩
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
end Thomson18.Deletion.Images.Fall.S051.C002
