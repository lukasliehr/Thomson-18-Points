import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 309790 through 309797 of forest segment 151 (3 roots,
walk cost 115). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S151.C063
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1bfe499450a021100520a8aa00b502250a4d5002a50000000000000000000000000000000000000000000000001ffe499450a021100520a8aa00b502250a0d5202a50000000000000000000000000000000000000000000000001ffe499450a02110052028aa00f5022558454048528"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8499450a021100520a8aa00fd0a2c0845420ab508499450a021100520a8aa00f5022d5a4540485288499450a021100520a8aa00f5022d0a4d5202a50"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S151.C063
