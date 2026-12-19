import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 171918 through 171919 of forest segment 83 (2 roots,
walk cost 115). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S083.C220
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1ffe491c50a221140500a00e8294aa2700584008f80000000000000000000000000000000000000000000000001ffe491450a221140500a00e8294aa370058400a780000000000000000000000000000000000000000000000001bfe491450a221140500a00e8294aa3700584008f8018b089d04c54d19c06220af5300d44609588c408cee7971fd5a491450a221140500a00e8284aa3700584008f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8491c50a221140500a00e8294aa37005ad000b888491c50a221140500a00e8294aa370058400af88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S083.C220
