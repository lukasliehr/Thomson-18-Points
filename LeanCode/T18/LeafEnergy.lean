import T18.LeafCell

/-! Lift the 153 packed pair prices to the strict energy comparison. -/
namespace Thomson18.Leaf
open CAP Finset
open Ordered (Pair ends pos pos_spec ends_spec)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem address_ok : ∀ i j : Label, i < j →
    slot 9 address (pos i j).val = i.val + 19*j.val := by decide +kernel

theorem reindex (p : Pair) : pos (ends p).1 (ends p).2 = p :=
  Fin.ext (by simp [Ordered.pos,Ordered.pair,(ends_spec p).2,Nat.mod_eq_of_lt p.isLt])

theorem sum_index (f : Pair → ℤ) :
    ∑ p, f p = Zonal.pairs (fun i j => f (pos i j)) :=
  calc
    _ = ∑ q ∈ (univ : Finset (Label × Label)).filter (fun q => q.1 < q.2),
        f (pos q.1 q.2) :=
      sum_bij' (fun p _ => ends p) (fun q _ => pos q.1 q.2)
        (fun p _ => mem_filter.mpr ⟨mem_univ _,(ends_spec p).1⟩)
        (fun _ _ => mem_univ _)
        (fun p _ => reindex p)
        (fun q hq => pos_spec _ _ (mem_filter.mp hq).2)
        (fun p _ => congrArg f (reindex p).symm)
    _ = _ := by
      rw [sum_filter, Fintype.sum_prod_type]
      rfl

def certificateValue (f : ℕ → ℕ) (i j : Label) : ℤ :=
  (f (pos i j).val : ℤ) - priceOffset

theorem sum_value (f : ℕ → ℕ) :
    Zonal.pairs (certificateValue f) = (addUp 153 f : ℤ) - 153 * priceOffset := by
  rw [show certificateValue f = (fun i j => (f (pos i j).val : ℤ) - priceOffset) from rfl,
      ← sum_index (fun p => (f p.val : ℤ) - priceOffset), addUp_eq,
      ← Fin.sum_univ_eq_sum_range, sum_sub_distrib]
  simp only [sum_const, card_univ, Pair, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.cast_sum]

theorem total_lt {a b : ℕ} {t : ℤ}
    (hz : 528137073097458258542592 <
      (a + 124515522497539473408 - (705587963447910334464 + 67108864 * b))/16384 *
        1000000000)
    (h : (b:ℤ) = 108 * 17179869184 + t) :
    Zonal.accept ((a : ℤ) - 153 * priceOffset - 2^26 * t) := by
  unfold Zonal.accept priceOffset
  omega

theorem total_sound {f : ℕ → ℕ} {n : ℕ} (h : totalOK (addUp 153 f) (traceAll n) = true) :
    (∀ p : Pair, f p.val < bad) ∧ Zonal.accept (Zonal.total (F n) (certificateValue f)) :=
  let h' := Bool.and_eq_true_iff.mp h
  let hsum : addUp 153 f < bad := Nat.blt_eq.mp h'.1
  have htotal : Zonal.total (F n) (certificateValue f) =
      (addUp 153 f : ℤ) - 153 * priceOffset - 2^26 * traceZ n :=
    congrArg (· - 2^26 * traceZ n) (sum_value f)
  ⟨fun p => lt_of_le_of_lt ((single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr p.isLt)).trans_eq (addUp_eq 153 f).symm) hsum,
   htotal.symm ▸ total_lt (a := addUp 153 f) (Nat.blt_eq.mp h'.2) (traceAll_cast n)⟩

def gAt (n : ℕ) (i j : Label) (k : Degree) := slot 40 (G n k) (i.val + 19*j.val)

theorem weights_ext (v : Degree → ℕ) (z : Degree → ℤ)
    (he : ∀ k, (v k : ℤ) = 17179869184 + z k) :
    (fun k => weight (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (some k)) = z := by
  funext k
  exact let hv : ![v 0,v 1,v 2,v 3,v 4,v 5] k = v k := by fin_cases k <;> rfl
        (congrArg (fun x : ℕ => (x:ℤ)-17179869184) hv).trans (by rw [he,add_sub_cancel_left])

theorem weights_G (n : ℕ) (i j : Label) :
    let v := gAt n i j
    (fun k => weight (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (some k)) =
      Ordered.D6.gram (F n) i j :=
  weights_ext (gAt n i j) _ (fun k => getG n k i j)

end
end Thomson18.Leaf

