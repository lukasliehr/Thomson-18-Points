import T18.LeafPilotTable3
import T18.LeafCatalog
namespace Thomson18.Leaf.Pilot
open CAP
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 30000
set_option Elab.async false

def g4 (k : Nat) : ℤ := (32-(k:ℤ))*1224744871+(k:ℤ)*1858063509
theorem code4 : catalogCheck w4 c4 = true := by decide +kernel
theorem rows4 : checkRows c4 g4 = true := by decide +kernel
theorem ok4 : ValidTable w4 g4 (readCols c4) := table_sound code4 rows4

end
end Thomson18.Leaf.Pilot
