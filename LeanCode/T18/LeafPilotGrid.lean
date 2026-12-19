import T18.LeafPilotTables
import T18.StrongNumeric

/-! This queue row is given in the opposite labeling. The entire grid
is checked at both endpoints and transported by affine interpolation. -/
noncomputable section
namespace Thomson18.Leaf.Pilot
open CAP Ordered
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option Elab.async false

def representative := Queue.records[51]'(by decide +kernel)
theorem mem : representative ∈ Queue.records := List.getElem_mem _
theorem graph_eq : representative.graph = key := by decide +kernel

def endpoint (p : Pair) :=
  let σ := Queue.applyCode representative.labels.rev
  Strong.rowInterval representative (σ (ends p).1) (σ (ends p).2)

def test (p : Pair) : Bool :=
  let u := endpoint p
  let v := slot 8 types p.val
  decide (cuts v 0 = 32 * (Ordered.floorD u.2 : ℤ)) &&
  decide (cuts v 32 = 32 * ((Ordered.floorD u.1:ℤ)+1))

theorem every_test : Ordered.every test = true := by decide +kernel

theorem covered_grid (p : Pair) (k : Nat) (hk : k ≤ 32) :
    pilotGrid p k = Strong.integerGrid mem p k :=
  let v := slot 8 types p.val
  let u := endpoint p
  let testp := Bool.and_eq_true_iff.mp (Ordered.every_sound every_test p)
  have lo : cuts v 0 = 32 * (Ordered.floorD u.2 : ℤ) := of_decide_eq_true testp.1
  have hi : cuts v 32 = 32 * ((Ordered.floorD u.1:ℤ)+1) := of_decide_eq_true testp.2
  show cuts v k = (((32-k : Nat):ℤ) * Ordered.floorD u.2 +
     (k:ℤ) * ((Ordered.floorD u.1:ℤ)+1)) from by
    rw [Nat.cast_sub hk]
    exact mul_left_cancel₀ (show (32:ℤ) ≠ 0 by decide)
      (by rw [affine v k,lo,hi]; push_cast; ring)

theorem transport {g h : Ordered.D6.Grid} {b : Tree.Box}
    (eq : ∀ p k, k ≤ 32 → g p k = h p k) (hn : Ordered.D6.Numeric g b) :
    Ordered.D6.Numeric h b :=
  let ⟨F,m,ht,hc⟩ := hn
  ⟨F,m,ht,fun i j hij =>
    let ⟨hl,hu,hprice⟩ := hc i j hij
    ⟨hl,hu, fun s h1 h2 => by
      rw [← eq _ s (h2.le.trans hu), ← eq _ (s+1) (Nat.succ_le_of_lt h2 |>.trans hu)]
      exact hprice s h1 h2⟩⟩

end Thomson18.Leaf.Pilot

