import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 283687 through 283698 of forest segment 138 (5 roots,
walk cost 274). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S138.C028
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "8b4b8c0185057aa0c89da2194ee092067a44d44560533b7c3e4954202022150540a00d208ca88be01a8400f800000000000000000000000000000000000000000000000023fe4954202022150540a00d2084a88be01a8400f800000000000000000000000000000000000000000000000017fe4954202022150140a00da28ca80be01a8400f800000000000000000000000000000000000000000000000013fe4954202022150140a00d228ca88be01a8400f800000000000000000000000000000000000000000000000023fe4954202022150140a00d2284a88be01a8400f8005041963028293bdb171584240c3285aa43cee101914ac14d0e4954202022150140a00c228ca88be01a8400f800000000000000000000000000000000000000000000000023fe4954202020150140a00d228ca88be01a8400f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "64954202022150540a00da28ca88be01a8400f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "84954302022150540a00daa8c088bd045420179084954302022150540a00daa8c088b40454205f9084954302022150540a00d800ca88be06aa400f9084954302022150540a00d800ca88bc06aa401f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S138.C028
