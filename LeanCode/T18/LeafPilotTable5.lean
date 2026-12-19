import T18.LeafPilotTable4
import T18.LeafCatalog
namespace Thomson18.Leaf.Pilot
open CAP
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 30000
set_option Elab.async false

def g5 (k : Nat) : ℤ := (32-(k:ℤ))*1536229149+(k:ℤ)*2000000001
theorem code5 : catalogCheck w5 c5 = true := by decide +kernel
theorem rows5 : checkRows c5 g5 = true := by decide +kernel
theorem ok5 : ValidTable w5 g5 (readCols c5) := table_sound code5 rows5

end
end Thomson18.Leaf.Pilot
