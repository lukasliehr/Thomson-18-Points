import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 283681 through 283681 of forest segment 138 (1 roots,
walk cost 86). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S138.C026
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "4e41963028293bdb089584190d0285aa43cee101914ae804494954302022150540a00d288ca883e0160100f801460b88c12cb16a13038de04102e3b151298704b44b7819b1bc4954302002150540a00daa08a883e0160100f801460948012db08a12f38dcc3a08148151298707344b7b34e99e4954302000150540a00daa0ca883e0160100f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "44954302022150540a00daa8ca883e0160100f90"⟩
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
end Thomson18.Deletion.Images.Fall.S138.C026
