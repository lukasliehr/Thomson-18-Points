import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 257779 through 257779 of forest segment 125 (1 roots,
walk cost 584). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S125.C082
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "17fe695c10a020140540a00f8084a80da84aa402b801e6129904352e19c8102cb1032285344e4acd0094ef20ec1881695c10a020140540a00f8084a80da80aa402b80000000000000000000000000000000000000000000000001bfe695c10a020140540a00f8084a809a84aa402b801ab08e0e3c44c0188a2a12f5340c8a20408966195c979ced534695c10a020140540a00f8084a809a80aa402b800000000000000000000000000000000000000000000000023fe695c10a020140540a00f8084a805a80aa402b801e6129904352e19c8102cb1032285344e4acd0094ef20e068c3695c10a020140540a00f0084a80da80aa402b800000000000000000000000000000000000000000000000023fe695c10a020140540a00f0084a805a80aa402b801e6129904352e19c8102cb1032285344e4acd0094ef20c11015695c10a020140440a00f8084aa0da84aa402b801ab08e0e3c44c0188a2a12f5340c8a20408966195c979e8685d695c10a020140440a00f8084aa09a84aa402b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7695c10a020140540a00f8084aa0da84aa402b90"⟩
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
end Thomson18.Deletion.Images.Fall.S125.C082
