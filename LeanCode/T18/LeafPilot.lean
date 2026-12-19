import T18.LeafPilotBatch
import T18.LeafPilotGrid
import T18.LeafPilotPath
import T18.CompactCover

/-! A complete numerical certificate for one strong-domain record.
The compact 255-leaf tree replaces a 9,553-leaf subdivision. -/
namespace Thomson18.Leaf.Pilot
noncomputable section

theorem price (j : Nat) (hj : j < 255) (b : Tree.Box)
    (hb : Encodes (pointBox j) b) :
    Ordered.D6.Numeric (Strong.integerGrid mem) b :=
  transport covered_grid (Layout.thirty.check_sound
    (entries := 540) (cat := cat) (types := types) (pb := pointBox j) (w := record j)
    valid hb (upto255 j hj))

theorem arithmetic :
    Strong.Arithmetic (Strong.integerGrid mem) Compact.tree_8c8277a1f745c469 Tree.full 0 :=
  walk_sound (P := fun _ b => Ordered.D6.Numeric (Strong.integerGrid mem) b) price verified

theorem row_eq {r : Queue.Row} (hr : r ∈ Queue.records) (he : r.graph = key) :
    r = representative :=
  have hn : (Queue.records.map Queue.Row.graph).Nodup :=
    Queue.partition.1.symm ▸ Queue.partition.2.2.1
  List.inj_on_of_nodup_map hn hr mem (he.trans graph_eq.symm)

theorem plan_eq {s : Nat × Strong.Plan} (hs : s ∈ Compact.plans) (he : s.1 = key) :
    s.2 = Compact.tree_8c8277a1f745c469 :=
  let ⟨z,_,hz⟩ := List.mem_map.mp (show s ∈ Strong.archive.map Compact.update from hs)
  have e : z.1 = key := (congrArg Prod.fst hz).trans he
  (congrArg Prod.snd hz).symm.trans <|
    (congrArg (fun k => Compact.choose k z.2) e).trans (by rfl)

theorem entry (r : Queue.Row) (hr : r ∈ Queue.records)
    (s : Nat × Strong.Plan) (hs : s ∈ Compact.plans)
    (he : s.1 = r.graph) (hk : r.graph = key) :
    Strong.Arithmetic (Strong.integerGrid hr) s.2 Tree.full 0 := by
  rw [plan_eq hs (he.trans hk)]
  exact (show Strong.integerGrid hr = Strong.integerGrid mem from
    by cases row_eq hr hk; rfl).symm ▸ arithmetic

def Remaining : Prop :=
  ∀ r : Queue.Row, ∀ hr : r ∈ Queue.records, ∀ s ∈ Compact.plans,
    s.1 = r.graph → r.graph ≠ key → Strong.Arithmetic (Strong.integerGrid hr) s.2 Tree.full 0

theorem finish (h : Remaining) : Compact.IntegerPrices :=
  fun r hr s hs he =>
    if hk : r.graph = key then entry r hr s hs he hk else h r hr s hs he hk

theorem strict (Y : Configuration) (hy : Admissible Y) (hf : Queue.Fits representative.box Y) :
    U < energy Y :=
  let h := Strong.compare_sound
    (Strong.compare_of_arithmetic Compact.ok_8c8277a1f745c469 arithmetic) 0
  let E := (Strong.grid_eq mem) ▸ h.2
  (Strong.apply_prices h.1 E (perm_adm hy (Queue.perm mem).symm)
    (Strong.to_full mem hy hf)).trans_eq (perm_energy Y (Queue.perm mem).symm)

#print axioms entry
#print axioms finish
#print axioms strict
end
end Thomson18.Leaf.Pilot

