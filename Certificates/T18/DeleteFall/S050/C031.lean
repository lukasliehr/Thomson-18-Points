import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 103309 through 103309 of forest segment 50 (1 roots,
walk cost 44). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S050.C031
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "1bfe791c112020100500ac0a8549554aa84aa01028822032de3838ed4302a111258adaa419c409d2f009832c1aa488791c112020100500ac0a85495542a84aa010288228025901bdae11d462142b8b1484b405740c410d670bde2889791c1120201005008c0a8549554aa84aa010288228025901bdae11d462142b8b1484b405740c410d670beadda1791c1120201005008c0a85495542a84aa01028804d4ad0a330e083a2f2906129c86829cc7b52b1883102258816790c112020100500ac0a8549554aa84aa0502881606bcc570ce24409160549219cb78e2101d2d61548142f9493790c112020100500ac0a85495542a84aa05028804d4ad0a330e083a2f2906129c86829cc7b52b1883102064c91790c112020100500a80a8549554aa84aa050288000000000000000000000000000000000000000d55482010fff790c1120201005008c0a8549554aa84aa050288000000000000000000000000000000000000000d55482010fff790c1120201005008c0a85495542a84aa0502881261bd6469dc8040512a82c219c9581a28a1501b1e509f1d090690c112020100500ac0a8549554aa84aa0502882291a164741af01c462a82c8a90b481a2838c41b1e509d2e08e391c112020100500ac0a8549554aa84aa0102881261bd6471da8040512a82c219cb481a28a1501b1e509ff45b2391c112020100500ac0a85495542a84aa0102881261bd6471da8040512a82c219cb481a28a1501b1e509d3208e390c112020100500ac0a8549554aa84aa050288"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8791c112020100500ac0a854d554aa84aa050288"⟩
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
end Thomson18.Deletion.Images.Fall.S050.C031
