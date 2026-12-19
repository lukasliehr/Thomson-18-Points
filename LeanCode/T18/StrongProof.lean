import T18.StrongKernel
import T18.TreeOrdered
import T18.OrderedGrid
import T18.QueueReduction

/-! A strong tree splits the graph in its original labeling.
The reference record is expressed in queue labels. We transport each
pair back to the queue exactly once before using the chord comparison. -/
namespace Thomson18.Strong
noncomputable section
open scoped RealInnerProductSpace
open Thomson18.Tree

def priced (g : Grid) (_j : Nat) (b : Box) : Prop :=
  ∀ Y, Admissible Y → Contains g (chord Y) b → U < energy Y

def Prices (g : Grid) : Plan → Box → Nat → Prop
  | .batch n t, b, start => Leaves (priced g) 101 n t b start
  | .fork i k l r, b, start =>
      Prices g l (below b i k) start ∧ Prices g r (above b i k) (start + size l)

theorem index_valid {i k : Nat} {b : Box} (h : interior i k b = true) : i < 153 :=
  Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

theorem apply_prices {g : Grid} {t : Plan} {b : Box} {start : Nat}
    (h : Verified t b) (hp : Prices g t b start)
    {Y : Configuration} (ha : Admissible Y) (hb : Contains g (chord Y) b) :
    U < energy Y := by
  induction h generalizing start
  case batch n t b hv =>
    exact let ⟨_,_,cost,box⟩ := reach (P := priced g) hv hp hb
          cost Y ha box
  case fork i k l r b hi _ _ ihl ihr =>
    exact (Tree.split hb ⟨i,index_valid hi⟩ k).elim
      (ihl (start := start) (show _ ∧ _ from hp).1)
      (ihr (start := start + size l) (show _ ∧ _ from hp).2)

def rowInterval (r : Queue.Row) (i j : Label) : Nat × Nat :=
  if i < j then Queue.ends r.box i j else Queue.ends r.box j i

theorem row_cover {r : Queue.Row} {Y : Configuration} (hf : Queue.Fits r.box Y)
    {i j : Label} (hne : i ≠ j) :
    ((rowInterval r i j).1 : ℝ) ≤ (⟪Y i,Y j⟫+1)*10^9 ∧
    (⟪Y i,Y j⟫+1)*10^9 ≤ ((rowInterval r i j).2 : ℝ) :=
  (lt_or_gt_of_ne hne).elim
    (fun h => by simpa only [rowInterval, if_pos h] using hf i j h)
    (fun h => by
      simpa only [rowInterval, if_neg h.not_gt, real_inner_comm (Y j) (Y i)] using hf j i h)

def recordGrid {r : Queue.Row} (hr : r ∈ Queue.records) : Grid := fun p =>
  let σ := (Queue.perm hr).symm
  Ordered.gridPoint (rowInterval r (σ (Ordered.ends p).1) (σ (Ordered.ends p).2))

theorem to_full {r : Queue.Row} (hr : r ∈ Queue.records)
    {Y : Configuration} (ha : Admissible Y) (hf : Queue.Fits r.box Y) :
    Contains (recordGrid hr) (chord (Y ∘ (Queue.perm hr).symm)) full :=
  fun p =>
    let σ := (Queue.perm hr).symm
    let ij := Ordered.ends p
    have hne := σ.injective.ne (Ordered.ends_spec p).1.ne
    Ordered.chord_enclosure (rowInterval r (σ ij.1) (σ ij.2))
      (chord (Y ∘ σ) p) (product (Y ∘ σ) p)
      (norm_nonneg _) (Tree.chord_sq (perm_adm ha σ) p) (row_cover hf hne)

def PricedArchive (xs : List (Nat × Plan)) :=
  ∀ r : Queue.Row, ∀ hr : r ∈ Queue.records, ∀ s ∈ xs,
    s.1 = r.graph → Prices (recordGrid hr) s.2 full 0

theorem reduce {xs : List (Nat × Plan)} (h : Checked xs)
    (hkeys : xs.map Prod.fst = Queue.trees) (hp : PricedArchive xs) :
    Queue.TreeExclusions :=
  fun r hr hg Y ha hf =>
    let ⟨s,hs,he⟩ := List.mem_map.mp (hkeys.symm ▸ hg : r.graph ∈ xs.map Prod.fst)
    (apply_prices (h s hs) (hp r hr s hs he)
      (perm_adm ha (Queue.perm hr).symm) (to_full hr ha hf)).trans_eq
      (perm_energy Y (Queue.perm hr).symm)

end
end Thomson18.Strong

