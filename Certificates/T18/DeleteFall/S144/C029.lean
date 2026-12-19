import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 295785 through 295785 of forest segment 144 (1 roots,
walk cost 120). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S144.C029
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "1025a5e101867531d069225091a5199e77450a0093062fa504d4954312022150140a00d3802b803d200f800c2822a4240f33970384822b06d8a18a0093073ceb1942433607da54954312022150140a00d3802b803d000f800c281025a5e101867531d069225091a5199e77450a0093062d321144954312022150140a00d3802b802d200f800c280c569e240242a4398f58a03684867946851dd1830024ac358cd4954312022150140a00d2802b803d200f800c282212a986425f070963011a78a1270b4ae52c0c7888680df59a84954312022150140200d3802b803d200f800c281243a9a008ca85b99179a0220466694ee8a1e24c1405b1f8ccc4954312020150140a00d3802b803d200f800c2822b2058e335f04a8a011c688a12c536063804b2bc2371153dbe4954312000150540a00d3800f813c200f800c28202205af00d458a50e32cec3c584680493142343d5072e6e4904954310022150540a00d3802b803d200f800c28"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "64954312022150540a00d3802f813d200f800c28"⟩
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
end Thomson18.Deletion.Images.Fall.S144.C029
