import T18.LeafPilotTable0
import T18.LeafCatalog
namespace Thomson18.Leaf.Pilot
open CAP
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 30000
set_option Elab.async false

def g1 (k : Nat) : ℤ := (32-(k:ℤ))*715541752+(k:ℤ)*1122497217
theorem code1 : catalogCheck w1 c1 = true := by decide +kernel
theorem rows1 : checkRows c1 g1 = true := by decide +kernel
theorem ok1 : ValidTable w1 g1 (readCols c1) := table_sound code1 rows1

end
end Thomson18.Leaf.Pilot
