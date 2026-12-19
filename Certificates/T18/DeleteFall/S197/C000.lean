import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 403564 through 403825 of forest segment 197 (9 roots,
walk cost 114). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S197.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨9,hex% "849d4302120108400e052aa900fd48415704d0108499410a021108420e052aa900fd4845aa04d010869dc312120108400e852a0000f400715700aa70749d4302120140400c052aa940f368514b005508849d430a120140400c852a0940f368411f00aa40849d430a120140400c8522a940f54026d0811f00749d430a020140400c8522a940f54026d0813f00669d4302120148420c8522a940f5402650815500869d4302120148400c8522a940f5402650815700"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S197.C000
