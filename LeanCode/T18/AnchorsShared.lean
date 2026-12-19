import T18.AnchorsKShared
import T18.AnchorsReflHorner

/-! # Reuse of the common mode polynomials -/
namespace Thomson18.Anchors.Refl
open Finset
variable (r s t : ℝ)
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

theorem selectMode {n k d l : ℕ} {b tail : Pol}
    (h : isZero (sub (harmonic d l) b) = true)
    (hs : ev (harmonic n k) r s t = ev tail r s t) :
    ev (harmonic n k) r s t =
      ev (if n = d ∧ k = l then b else tail) r s t :=
  if he : n = d ∧ k = l then
    have e := ev_isZero r s t h
    by rw [if_pos he, he.1, he.2]; exact sub_eq_zero.mp ((ev_sub r s t _ _).symm.trans e)
  else by rw [if_neg he]; exact hs

theorem cachedMode_sound (n k : ℕ) :
    ev (harmonic n k) r s t = ev (cachedMode n k) r s t := by
  unfold cachedMode
  exact selectMode r s t m0_0_checked (
    selectMode r s t m1_0_checked (
    selectMode r s t m1_2_checked (
    selectMode r s t m2_0_checked (
    selectMode r s t m2_2_checked (
    selectMode r s t m3_0_checked (
    selectMode r s t m3_2_checked (
    selectMode r s t m3_4_checked (
    selectMode r s t m4_0_checked (
    selectMode r s t m4_2_checked (
    selectMode r s t m4_4_checked (
    selectMode r s t m5_0_checked (
    selectMode r s t m5_2_checked (
    selectMode r s t m5_4_checked (
    selectMode r s t m5_6_checked (
    selectMode r s t m8_0_checked (
    selectMode r s t m8_2_checked (
    selectMode r s t m8_4_checked (
    selectMode r s t m8_6_checked (
    selectMode r s t m8_8_checked (
    selectMode r s t m9_0_checked (
    selectMode r s t m9_2_checked (
    selectMode r s t m9_4_checked (
    selectMode r s t m9_6_checked (
    selectMode r s t m9_8_checked (
    selectMode r s t m9_10_checked (
    selectMode r s t m10_0_checked (
    selectMode r s t m10_2_checked (
    selectMode r s t m10_4_checked (
    selectMode r s t m10_6_checked (
    selectMode r s t m10_8_checked (
    selectMode r s t m10_10_checked (rfl))))))))))))))))))))))))))))))))

theorem cachedTerm_sound (D : Data) (n k : ℕ) :
    ev (termP D argU argV (argP vT) (argQ vT) n k) r s t =
      ev (cachedTerm D n k) r s t := by
  unfold termP cachedTerm
  split_ifs <;> first | rfl | exact (ev_smul r s t _ _).trans ((congrArg (fun v => ((D.ws n k : ℚ) : ℝ) * v) (cachedMode_sound r s t n k)).trans (ev_smul r s t _ _).symm)

theorem cached_sound {D : Data} (C : List Pol)
    (h : isZero (sub (cachedWith D) (horner vT C)) = true) :
    ev (coreP D vT) r s t = ev (horner vT C) r s t :=
  have hs : ev (sumRange (layerP D vT) D.d) r s t =
      ev (sumRange (cachedLayer D) D.d) r s t := by
    simp only [ev_sumRange, layerP, cachedLayer, cachedTerm_sound]
  have he := ev_isZero r s t h
  (coreWith_congr r s t (D := D) vT hs).trans
    (sub_eq_zero.mp ((ev_sub r s t _ _).symm.trans he))

end Thomson18.Anchors.Refl
