import T18.LeafLiteDemo
import T18.LeafJoined80
namespace Thomson18.Leaf.Lite.Joined80
noncomputable section
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
def paidBatch := xs0.map lift
theorem positions : Short.matched Faster.tickets paidBatch = true := by decide +kernel
theorem count : xs0.length = 1453 ∧ (xs0.map Record.n).sum = 9608 := by decide +kernel
def Remaining : Prop :=
  ∀ s ∈ Faster.tickets, s.target ∉ Short.batch.map Short.Record.key →
    s.target ∉ Demo.group.map Short.Record.key →
    s.target ∉ paidBatch.map Short.Record.key → Faster.Numeric s
theorem discharge (h : Remaining) : Faster.IntegerPrices :=
  Demo.discharge fun s hs a b =>
    if hk : s.target ∈ paidBatch.map Short.Record.key then
      Short.covered_of (transport h0) positions hs hk
    else h s hs a b hk
#print axioms discharge
end
end Thomson18.Leaf.Lite.Joined80
