import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 319352 through 319352 of forest segment 155 (1 roots,
walk cost 216). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S155.C068
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "1bfe495440a022100540a8aa00e8a035211b4002f40000000000000000000000000000000000000000702e820327ff495440a022100540a8aa00e8a025211b4002f40000000000000000000000000000000000000000000000001bfe495440a02210054028aa00e8a835211b4002f40000000000000000000000000000000000000000702e820327ff495440a02210054028aa00e8a825211b4002f401ea2b10674091585a20246742a2b2b8f01340c7a42430c3188c495440a022000540a8aa00e8a835211b4002f40000000000000000000000000000000000000000702e820327ff495440a022000540a8aa00e8a825211b4002f40000000000000000000000000000000000000000000000001bfe495410a02210054028aa00e8a835211b4002f40000000000000000000000000000000000000000000000001bfe495410a022000540a8aa00e8a835211b4002f40122231c879ca6185aa045701016d2b8248b1484bcf030c4688c495410a020100540a8aa00e8a835211b4002f400000000000000000000000000000000000000000000000023fe495400a022100540a8aa00e8a035211b4002f400000000000000000000000000000000000000000000000023fe495400a02210054028aa00e8a835211b4002f40041225ab1b0a0328f143a0f204026a98670ca74bd7182395dab495400a022000540a8aa00e8a835211b4002f400000000000000000000000000000000000000000000000023fe495400a020100540a8aa00e8a835211b4002f40"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495450a022100540a8aa00e8a835211b4002f48"⟩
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
end Thomson18.Deletion.Images.Fall.S155.C068
