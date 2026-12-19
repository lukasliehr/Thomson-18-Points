import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 337485 through 337485 of forest segment 164 (1 roots,
walk cost 442). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S164.C122
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "17fe719050a021148520a8aa90481002aa4a82558201711c0470188c5352e2a1e183824322272898a1a5ed02e0c849719050a021148520a8aa90481002aa4a82518200000000000000000000000000000000000000000000000017fe719050a021148520a8a890481002aa4a8254a200000000000000000000000000000000000000000000000023fe719050a021148520a8a890481002aa4a8254820"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6719050a021148520a8ab90481002aa4a8255a20"⟩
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
end Thomson18.Deletion.Images.Fall.S164.C122
