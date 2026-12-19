import T18.CompactData
import T18.StrongVerified

/-! Replace only the shape of a tree, keeping the exact graph key,
inverse permutation, run grid and target inequality. Unchanged trees
reuse the original structural certificate. -/
noncomputable section
namespace Thomson18.Compact
open Strong _root_.Thomson18.Tree

def update (s : ℕ × Plan) : ℕ × Plan := (s.1, choose s.1 s.2)
def plans : List (ℕ × Plan) := Strong.archive.map update

theorem checked : Strong.Checked plans :=
  fun s hs =>
    let ⟨p,hp,e⟩ := List.mem_map.mp (show s ∈ Strong.archive.map update from hs)
    e ▸ choose_ok p.1 p.2 (archive_valid p hp)

theorem keys : plans.map Prod.fst = Queue.trees :=
  ((List.map_map (f := update) (g := Prod.fst) (l := Strong.archive)).trans (show Strong.archive.map (Prod.fst ∘ update) = Strong.archive.map Prod.fst from rfl)).trans archive_keys

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem total : plans.length = 50 ∧ Strong.count plans = 119476 := by decide +kernel

def IntegerPrices : Prop :=
  ∀ r : Queue.Row, ∀ hr : r ∈ Queue.records, ∀ s ∈ plans,
    s.1 = r.graph → Arithmetic (integerGrid hr) s.2 Tree.full 0

theorem prices_of (h : IntegerPrices) : PricedArchive plans :=
  fun r hr s hs he =>
    (grid_eq hr) ▸ (compare_sound
      (compare_of_arithmetic (checked s hs) (h r hr s hs he)) 0).2

theorem exclude (h : IntegerPrices) : Queue.TreeExclusions :=
  reduce checked keys (prices_of h)

#print axioms checked
#print axioms keys
#print axioms total
#print axioms exclude
end Thomson18.Compact
