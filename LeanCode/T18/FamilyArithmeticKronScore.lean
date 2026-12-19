import T18.FamilyArithmeticKronRows
import T18.FactorEnergy

/-! Recover the score after removing the 153 price offsets and the
90 shifted diagonal entries of the five Gram matrices. -/
noncomputable section
namespace Thomson18.Whole.Factor.FamilyArithmetic.Kron
open CAP CAP.Enum Finset
open FactorReplay (G force)
set_option Elab.async false

theorem sub_bias (p : Label → Label → ℕ) :
    Zonal.pairs (fun i j => (p i j:ℤ) - 2^62) =
      (FactorReplay.sum p:ℤ) - 153*2^62 := by
  rw [FactorReplay.sum_spec, ← FactorReplay.pairs_count]
  simp only [Zonal.pairs, Nat.cast_sum, sum_mul, ← sum_sub_distrib, apply_ite Nat.cast,
    Nat.cast_zero, ite_mul, one_mul, zero_mul, ite_sub_ite, sub_zero]

theorem prices_eq (u : ℕ) :
    Zonal.pairs (price u) = (charged u:ℤ) - 153*2^62 :=
  sub_bias (fun i j => slot 64 u (Queue.pairNo i j))

theorem threshold (s t : ℕ) (p a : ℤ) (hp : p = (s:ℤ) - 153*2^62)
    (ha : (t:ℤ) = 90*17179869184 + a) (h : above s t = true) :
    Zonal.accept (p - 2^26 * a) := by
  simp only [above, Nat.blt_eq, Nat.mul_eq, Nat.sub_eq, Nat.add_eq, Nat.shiftRight_eq,
    Nat.shiftRight_eq_div_pow] at h
  unfold Zonal.accept
  omega

theorem force_body (p : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (a b c d e : ℕ) :
    (frcN a fun r => frcN b fun s => frcN c fun t => frcN d fun u => frcN e fun v =>
      p r s t u v) = p a b c d e := by
  simp only [force]

theorem matrix_eq (m : ℕ → ℕ) (u n : ℕ) :
    matrix m u n = (above (charged u) (trace n) && Queue.allPairs (part m u n)) :=
  force_body (body m u) (G n 0) (G n 1) (G n 2) (G n 3) (G n 4)

theorem runs {m : ℕ → ℕ} {w u n : ℕ} (he : encoded w n = true)
    (h : matrix m u n = true) : Bounds m w (price u) :=
  let ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ((matrix_eq m u n).symm.trans h)
  ⟨threshold (charged u) (trace n) _ _ (prices_eq u) (trace_eq he) ha, price_rows he hb⟩

theorem packed_eq (m : ℕ → ℕ) (w u : ℕ) :
    passed m w u =
      (Nat.blt w (1 <<< 6048) && (encoded w (expand w) && matrix m u (expand w))) :=
  congrArg (fun b => Nat.blt w (1 <<< 6048) && b)
    (force (expand w) (fun n => encoded w n && matrix m u n))

theorem sound {m : ℕ → ℕ} {w u : ℕ} (h : passed m w u = true) :
    w < capacity 5 ∧ Bounds m w (price u) :=
  let ⟨hw,h'⟩ := Bool.and_eq_true_iff.mp ((packed_eq m w u).symm.trans h)
  let ⟨he,hm⟩ := Bool.and_eq_true_iff.mp h'
  ⟨(Nat.blt_eq.mp hw).trans_eq (show 1 <<< 6048 = capacity 5 by decide +kernel), runs he hm⟩

#print axioms sound
end Thomson18.Whole.Factor.FamilyArithmetic.Kron

