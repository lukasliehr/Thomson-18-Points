import T18.GraphBoundsFour
import T18.GraphBoundsCharge
import T18.GraphBoundsFeatures
noncomputable section
namespace Thomson18.Crossing.Price
open scoped RealInnerProductSpace
open CAP.Wsos CAP.ThreePoint Finset


def links (i j k l : Label) := (i = k ∧ j = l) ∨ (i = l ∧ j = k)

private theorem side :
    ∀ i j : Label, i ≠ j → kind i j = .side →
      links i j 0 2 ∨ links i j 0 3 ∨ links i j 1 2 ∨ links i j 1 3 := by
  unfold links
  decide +kernel

private theorem diag :
    ∀ i j : Label, i ≠ j → kind i j = .diagonal → links i j 0 1 ∨ links i j 2 3 := by
  unfold links
  decide +kernel

theorem same {Y : Configuration} {i j k l : Label} {p : Set ℝ} (h : links i j k l)
    (ht : ⟪Y k,Y l⟫ ∈ p) : ⟪Y i,Y j⟫ ∈ p :=
  h.elim (fun eq => by rw [eq.1,eq.2]; exact ht)
    (fun eq => by rw [eq.1,eq.2,real_inner_comm]; exact ht)

theorem inside_pair {Y : Configuration} (ha : Admissible Y)
    (hc : Cap Y) (hg : geom Y) {i j : Label} (hne : i ≠ j) :
    ⟪Y i,Y j⟫ ∈ interval (kind i j) :=
  have hb : ⟪Y i,Y j⟫ ∈ Set.Icc (-1:ℝ) 0.744 :=
    ⟨by simpa only [ha.2,one_mul] using neg_le_of_abs_le (abs_real_inner_le_norm (Y i) (Y j)),
      hc i j hne⟩
  match h : kind i j with
  | .side => (side i j hne h).elim (fun e => same e hg.side₁)
      (fun h' => h'.elim (fun e => same e hg.side₂)
        (fun f => f.elim (fun e => same e hg.side₃) (fun e => same e hg.side₄)))
  | .diagonal => (diag i j hne h).elim (fun e => same e hg.diagonal₁)
      (fun e => same e hg.diagonal₂)
  | .inter => hb
  | .ordinary => hb


end Thomson18.Crossing.Price

