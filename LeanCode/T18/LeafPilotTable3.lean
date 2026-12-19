import T18.LeafPilotTable2
import T18.LeafCatalog
namespace Thomson18.Leaf.Pilot
open CAP
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 30000
set_option Elab.async false

def g3 (k : Nat) : ℤ := (32-(k:ℤ))*1140175425+(k:ℤ)*1836305626
theorem code3 : catalogCheck w3 c3 = true := by decide +kernel
theorem rows3 : checkRows c3 g3 = true := by decide +kernel
theorem ok3 : ValidTable w3 g3 (readCols c3) := table_sound code3 rows3

end
end Thomson18.Leaf.Pilot
