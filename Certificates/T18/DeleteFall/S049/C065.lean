import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 101405 through 101405 of forest segment 49 (1 roots,
walk cost 141). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S049.C065
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "698350a72ce0308af606240bc8b70d4c8352728226121bc88d511c110020108500ac0a854155260595504ea001218346762c0a138cf416240bc8672d4888d85101a7825669b7511c110020108500ac0a854154260595504ea000054a90b7b0ed3385018624091664298e7b5278006514765c8b511c110020108500a40a854155360595504ea00181800eb30d027b54e292290bce434585025ab1894883ac6da2511c1100201085008c0a854155260595504ea00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "4511c112020108500ac0a854155360595505ea00"⟩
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
end Thomson18.Deletion.Images.Fall.S049.C065
