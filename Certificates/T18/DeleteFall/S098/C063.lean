import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 202235 through 202240 of forest segment 98 (5 roots,
walk cost 124). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S098.C063
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "13fe491451a023100540800e8a9007a780584002b880000000000000000000000000000000000000000000000023fe491451a021100540800e8a9007b680584002b880000000000000000000000000000000000000000000000023fe491451a021100540800e8a9007a780584002b881ac040f14bd4e1186558488639488c069581a6204a713d2f505491450a023100540800e8a9007b680584002b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "8491451a023100540800e8a9007b7805a5802a887491451a023100540800e8a9007b78058500ab888491451a023100540800e8a9007b7805a5002b888491451a023100540800e8a9007b78058400af888491451a023100540800e8a9007b7805a4002f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S098.C063
