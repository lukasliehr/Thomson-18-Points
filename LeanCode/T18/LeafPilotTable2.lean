import T18.LeafPilotTable1
import T18.LeafCatalog
namespace Thomson18.Leaf.Pilot
open CAP
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 30000
set_option Elab.async false

def g2 (k : Nat) : ℤ := (32-(k:ℤ))*1122497216+(k:ℤ)*1836305626
theorem code2 : catalogCheck w2 c2 = true := by decide +kernel
theorem rows2 : checkRows c2 g2 = true := by decide +kernel
theorem ok2 : ValidTable w2 g2 (readCols c2) := table_sound code2 rows2

end
end Thomson18.Leaf.Pilot
