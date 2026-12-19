import T18.LeafRunner
import T18.LeafRun8cef11052d8227d5
import T18.LeafRun3134030adf28554a
import T18.LeafRuna5e35b1fea843a45
namespace Thomson18.Leaf.Run
open _root_.Thomson18.Tree
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false

noncomputable def keys := [Pilot.key, G8cef11052d8227d5.key, G3134030adf28554a.key, Ga5e35b1fea843a45.key]

theorem done_keys : Covered keys := cons Pilot.entry (cons G8cef11052d8227d5.good (cons G3134030adf28554a.good (cons Ga5e35b1fea843a45.good (show Covered [] from fun _ h => nomatch h))))
theorem count : keys.length = 4 ∧ keys.Nodup := by decide +kernel
theorem registered : keys ⊆ Queue.trees := by decide +kernel
def Outstanding := Remaining keys
theorem discharge (h : Outstanding) : Compact.IntegerPrices := finish done_keys h
#print axioms discharge

end
end Thomson18.Leaf.Run
