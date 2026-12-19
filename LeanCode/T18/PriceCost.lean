import T18.MapCover
import T18.PriceLedger
import T18.MarkedSum
import T18.LabelledRoot

/-! The nine score constants and the passage from the three-point
comparison to a histogram inequality. The pair loss is counted 153 times
and the triple loss exactly 816 times. -/
noncomputable section
namespace Thomson18.Prices
open scoped RealInnerProductSpace
open Finset Zonal Labelled CAP.ThreePoint

def hvalue (c : Column) (Y : Configuration) (i j : Label) : ℝ :=
  let k := bins false Y i j
  shareSum c k (shift k ⟪Y i,Y j⟫)

def extra (c : Column) (Y : Configuration) : Pair :=
  fun i j => hvalue c Y (min i j) (max i j) / 2^49

theorem same_value (c : Column) (s : Bool) {Y : Configuration}
    (hd : DrawingCounts.Degrees Y) (i j : Label) :
    shareSum c (bins s Y i j) (shift (bins s Y i j) ⟪Y i,Y j⟫) = hvalue c Y i j :=
  let eq := (decode_bins s hd i j).2.2
  let eq' := (decode_bins false hd i j).2.2
  by simp only [hvalue,shareSum,selected,m0,m1,shift,width,left,
    eq.1,eq.2.1,eq.2.2,eq'.1,eq'.2.1,eq'.2.2]

theorem off_extra (c : Column) (s : Bool) {Y : Configuration} (hd : DrawingCounts.Degrees Y) :
    off (extra c Y) / 2 = -charge c (bins s Y) Y / 2^49 :=
  have sym : ∀ i j, extra c Y i j = extra c Y j i :=
    fun i j => by simp only [extra, min_comm i j, max_comm i j]
  have he : off (extra c Y) = pairs (fun i j => 2 * extra c Y i j) :=
    add_right_cancel (show off (extra c Y) + trace (extra c Y) = _ + trace (extra c Y)
      from (off_total _).trans ((pair_trace _ sym).symm.trans (add_comm _ _)))
  have hp : pairs (extra c Y) = (-1/2^49) * charge c (bins s Y) Y :=
    let g := fun i j => -shareSum c (bins s Y i j) (shift (bins s Y i j) ⟪Y i,Y j⟫)
    have hfg : pairs (extra c Y) = pairs (fun i j => (-1/2^49) * g i j) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        if hij : i < j then by
          simp only [if_pos hij, extra, min_eq_left hij.le, max_eq_right hij.le, g,
            same_value c s hd i j] <;> ring
        else by simp only [if_neg hij]
    hfg.trans (pairs_scale _ g)
  by rw [he,pairs_scale, hp]; ring

def floorVal (q : Offer) : ℝ := (q.C:ℝ) / 2^49 - q.E / (q.D:ℝ)

def colMatrix (z : ℤ) : Matrix Label (Fin 1) ℤ := fun _ _ => z

def zoneSeries (Y : Configuration) : List ℤ → ℕ → Pair
  | [], _ => fun _ _ => 0
  | z::zs, n => fun i j =>
      gram (colMatrix z) 49 i j * P n ⟪Y i,Y j⟫ + zoneSeries Y zs (n+1) i j

theorem zone_pos {Y : Configuration} (hy : Admissible Y) :
    ∀ (zs : List ℤ) (n : ℕ), 0 ≤ ∑ i, ∑ j, zoneSeries Y zs n i j
  | [], _ => by simp [zoneSeries]
  | z::zs, n => by
    simpa only [zoneSeries, sum_add_distrib] using
      add_nonneg (Zonal.projection (gram_psd (colMatrix z) 49) hy.2 n) (zone_pos hy zs (n+1))

theorem zone_diag {Y : Configuration} (hy : Admissible Y) (i : Label) :
    ∀ (zs : List ℤ) (n : ℕ), zoneSeries Y zs n i i =
      (((zs.map fun z => z*z).sum : ℤ):ℝ) / 2^98
  | [], _ => by simp [zoneSeries]
  | z::zs, n => by
    simp [zoneSeries, zone_diag hy i zs (n+1), gram_entry, colMatrix, hy.2, P_one] <;> ring

theorem zone_trace {Y : Configuration} (hy : Admissible Y) (q : Offer) :
    trace (zoneSeries Y q.Z 1) = 18 * (q.trace:ℝ) / 2^98 := by
  simp [trace, zone_diag hy, Offer.trace, Label] <;> ring

/-- The pair and triple obligations left after pricing. They are local
comparisons to the specified zonal and share polynomials. -/
def LocalTerms (Y : Configuration) : Prop :=
  ∀ j : Fin 9, ∃ s share : Triple,
    (∀ i, 0 ≤ ∑ a, ∑ b, s i a b) ∧ (∀ i, s i i i = 0) ∧
    (∀ i a b, CAP.ThreePoint.Distinct3 i a b → floorVal (offers j) ≤ tri s share i a b) ∧
    ∀ i a, i ≠ a → Labelled.K s share (zoneSeries Y (offers j).Z 1) (extra (columns j) Y) i a
      ≤ ‖Y i - Y a‖⁻¹

theorem trial {Y : Configuration} (hy : Admissible Y) (hd : DrawingCounts.Degrees Y)
    (hh : LocalTerms Y) : Cover.Trial Y :=
  fun mode j =>
    let ⟨s,share,hs,h0,ht,hk⟩ := hh j
    have hb := Labelled.compare (c := fun _ _ _ => floorVal (offers j))
      (loss := fun _ _ => 0) (extra := extra (columns j) Y) hs
      (zone_pos hy (offers j).Z 1) ht
      (fun i a h => (hk i a h).trans_eq (add_zero _).symm)
    have he : (offers j).estimate ≤
        energy Y + (-charge (columns j) (bins mode Y) Y / 2^49) :=
      have hz := zone_trace hy (offers j)
      by simp only [lower, Marked.dsum_const, h0, sum_const_zero, hz, off_zero,
           off_extra _ mode hd, zero_div, sub_zero, Offer.estimate, floorVal] at hb ⊢
         linarith only [hb]
    by linarith only [strict_base (good j), he]

#print axioms trial
end Thomson18.Prices
