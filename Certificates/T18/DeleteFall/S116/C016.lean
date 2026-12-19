import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 237900 through 237902 of forest segment 116 (2 roots,
walk cost 323). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C016
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "1bfe49d4302020140540a00eaa88aa340113a001788000000000000000000000000000000000000000000000001bfe49d4302020140540a00eaa88aa340107a0017881c61ad1053e2768580288894b151395cb03510185e231092c4649d4302020140540a00e8a88aa340113a0017880000000000000000000000000000000000000000000000023fe49d4302020140540a00e8a88aa340113a0015881854a8f17b606584820206e62560544ee789a88142430e1586e49d4302020140540a00e8a88aa340107a0017880000000000000000000000000000000000000000000000023fe49d4302020140540a00e8a88aa340107a001588000000000000000000000000000000000000000000000001bfe49d4302020140500a00eaa88aa340913a001788000000000000000000000000000000000000000000000001bfe49d4302020140500a00eaa88aa340907a001788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d4302020140540a00eaa88aa340916a005788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d4302020140540a00eaa88aa340917a001788"⟩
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
end Thomson18.Deletion.Images.Fall.S116.C016
