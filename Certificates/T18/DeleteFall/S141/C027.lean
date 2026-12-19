import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 290234 through 290234 of forest segment 141 (1 roots,
walk cost 152). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S141.C027
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "23fe495411a022150540a00d920360250203d000b880000000000000000000000000000000000000000000000013fe495411a022150540a00d908360254203d200b800000000000000000000000000000000000000000000000013fe495411a022150540a00d908360254203d000b88025640e02092652dd17a1a3238650bcc7489a882c0a8b167529495411a022150540a00d9083602542035000b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6495c11a022150540a00d928360254203d200b88"⟩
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
end Thomson18.Deletion.Images.Fall.S141.C027
