import T18.LeafPilotData
import T18.LeafCatalog
namespace Thomson18.Leaf.Pilot
open CAP
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 30000
set_option Elab.async false

def g0 (k : Nat) : ℤ := (32-(k:ℤ))*715541752+(k:ℤ)*1048808849
theorem code0 : catalogCheck w0 c0 = true := by decide +kernel
theorem rows0 : checkRows c0 g0 = true := by decide +kernel
theorem ok0 : ValidTable w0 g0 (readCols c0) := table_sound code0 rows0

end
end Thomson18.Leaf.Pilot
