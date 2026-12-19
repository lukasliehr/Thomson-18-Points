import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 215384 through 215384 of forest segment 105 (1 roots,
walk cost 153). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S105.C037
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "23fe49d4502020140540200e8a89a8017c1740205200000000000000000000000000000000000000000000000023fe49d4502020140540200e8a89a8017c1740085200000000000000000000000000000000000000000000000023fe4954502020140540a00e8a89a8017c1740284200000000000000000000000000000000000000000000000023fe4954502020140540a00e8a89a8017c1740281201e5040e3209415998e6a6280ba24194e9101a682d8a43f4255a4954502020140540a00e8a89a8015c1741284200860a04d639f18152750d6041d2a62c232b8903444d783119a84954502020140540200e8a89a8017c1740285200611240e6bcb1828c442cec41d4c5804670c254922f834eee744954502020140540200e8a89a8017c174028500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "549d4702020140540a00e8a89a8017c174128520"⟩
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
end Thomson18.Deletion.Images.Fall.S105.C037
