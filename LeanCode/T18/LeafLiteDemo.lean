import T18.LeafOrdinary
import T18.LeafLiteBridge
import T18.LeafLitePilot

/-! Cross-check the lean-import-only group against the released ticket list. -/
namespace Thomson18.Leaf.Lite.Demo
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

def group := batch.map lift

theorem positions : Short.matched Faster.tickets group = true := by decide +kernel
theorem disjoint :
    (Short.batch.map Short.Record.key ++ group.map Short.Record.key).Nodup :=
  by decide +kernel

def Remaining : Prop :=
  ∀ s ∈ Faster.tickets, s.target ∉ Short.batch.map Short.Record.key →
    s.target ∉ group.map Short.Record.key → Faster.Numeric s

theorem reduced (h : Remaining) : Short.Outstanding :=
  fun s hs h0 =>
    if hk : s.target ∈ group.map Short.Record.key then
      Short.covered_of (transport paid) positions hs hk
    else h s hs h0 hk

theorem discharge (h : Remaining) : Faster.IntegerPrices := Short.discharge (reduced h)

#print axioms discharge
end
end Thomson18.Leaf.Lite.Demo

