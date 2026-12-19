import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 86326 through 86327 of forest segment 42 (2 roots,
walk cost 309). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S042.C032
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1ffe511c11a021100520a00a855455370054084aa800000000000000000000000000000000000000000000000023fe511811a021100520a00a85445527015c280aa0022a720070acac2353030de28902f321502b98349c405b5e1a69511811a021100520a00a85445527015c080aa0816a0190e8362c49444784674ac6c522303b40e3102513d554a8511011a021100520a40a85545537005c200aa080000000000000000000000000000000000000000000000023fe511011a021100520a40a85445537015c200aa080000000000000000000000000000000000000000000000023fe511011a021100520a40a85445537005c280aa000000000000000000000000000000000000000000000000023fe511011a021100520a40a85445537005c080aa08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8511c11a021100520a40a855455370154084aa88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "5511c11a021100520a40a85545537015c280aa08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S042.C032
