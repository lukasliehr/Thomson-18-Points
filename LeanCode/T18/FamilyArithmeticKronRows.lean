import T18.FamilyArithmeticKronGram
import T18.FamilyArithmeticWord

/-! Soundness of reusing the five Gram words for all active table requests. -/
noncomputable section
namespace Thomson18.Whole.Factor.FamilyArithmetic.Kron
open CAP CAP.Enum Queue
open FactorReplay (G force)
set_option Elab.async false

def part (m : ℕ → ℕ) (u n : ℕ) :=
  pair m u (G n 0) (G n 1) (G n 2) (G n 3) (G n 4)

def atPair (n : ℕ) (i j : Vertex) (k : Fin 6) :=
  slot 40 (G n k) (i.val+19*j.val)

def vect (f : Fin 6 → ℕ) := vec (f 0) (f 1) (f 2) (f 3) (f 4)

theorem vect_get (f : Fin 6 → ℕ) (k : Fin 5) :
    vect f k.castSucc = f k.castSucc := by fin_cases k <;> rfl

theorem vect_aux (f : Fin 6 → ℕ) (z : Fin 5 → ℤ)
    (h : ∀ q : Fin 5, z q + 17179869184 = (f q.castSucc : ℤ)) :
    vect f = extend z :=
  funext fun k =>
    Fin.lastCases (n := 5) (motive := fun t => vect f t = extend z t) rfl
      (fun q =>
        by rw [vect_get, extend, dif_pos (show q.castSucc.val < 5 from q.isLt)]
           exact ((congrArg Int.toNat (h q)).trans (Int.toNat_natCast _)).symm) k

theorem vect_spec {w n : ℕ} (h : encoded w n = true) (i j : Vertex) :
    vect (atPair n i j) = extend (products (decode 5 w) i j) :=
  vect_aux _ _ (fun q => (add_comm _ _).trans (gram_read h i j q).symm)

theorem wide_spec {w n : ℕ} (h : encoded w n = true) (i j : Vertex) :
    wide (products (decode 5 w) i j) = true :=
  (allBelow_iff (fun k => decide (0 ≤ products (decode 5 w) i j (Zonal.Lanes.idx k) + 17179869184)) 5).mpr fun k _ =>
    let e := gram_read h i j (Zonal.Lanes.idx k)
    decide_eq_true ((Nat.cast_nonneg _).trans_eq (e.trans (add_comm _ _)))

theorem vals_eq (m : ℕ → ℕ) (u : ℕ) (g : Fin 6 → ℕ) (i j : Vertex) (hi : i < j) :
    pair m u (g 0) (g 1) (g 2) (g 3) (g 4) i j =
      allBelow (fun k =>
        if Nat.beq (bits (m (pairNo i j)) k) 1 then
          Core.ok k (slot 64 u (pairNo i j)) (vect fun t => slot 40 (g t) (i.val+19*j.val))
        else true) 15 := by
  simp only [pair,if_pos hi,force,evalAt,several,vect,Nat.add_eq,Nat.mul_eq]

theorem price_rows {w n : ℕ} {m : ℕ → ℕ} {u : ℕ}
    (he : encoded w n = true) (hs : allPairs (part m u n) = true)
    (i j : Vertex) (hi : i < j) (k : ℕ) (hk : k < 15)
    (hm : (m (pairNo i j)).testBit k = true) :
    FamilyRows k (products (decode 5 w) i j) (price u i j) :=
  have ha := (vals_eq m u (G n) i j hi).symm.trans (allPairs_sound hs i j)
  have hb : Nat.beq (bits (m (pairNo i j)) k) 1 = true :=
    Nat.beq_eq.mpr ((bits_one_iff _ _).mpr hm)
  have hc : Core.ok k (slot 64 u (pairNo i j)) (vect (atPair n i j)) = true := by
    have hv := (allBelow_iff _ _).mp ha k hk
    rw [if_pos hb] at hv
    exact hv
  Core.all_rows hk (wide_spec he i j) ((congrArg (Core.ok k (slot 64 u (pairNo i j)))
    (vect_spec he i j)).symm.trans hc)

end Thomson18.Whole.Factor.FamilyArithmetic.Kron

