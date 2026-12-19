import T18.AnchorsFree
import T18.AnchorsGapBase

/-! # A common-free comparison on realizable triples

The real reduction passes both Cauchy inequalities to the numerical checker.
Either endpoint can supply the non-contact chord. The choice can depend on
the third vertex because each polynomial is symmetric in the two chords. -/
noncomputable section
namespace Thomson18.Anchors
open Finset Refl
open scoped RealInnerProductSpace Classical

theorem guard_of_unit {X : Configuration} (hy : Admissible X) (i j k : Label) :
    Refl.guard ‖X i-X k‖ ‖X j-X k‖ ⟪X i,X j⟫ ≤ 0 :=
  have ha := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (X i+X j) (X k)) 2
  have hs := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (X i-X j) (X k)) 2
  have hp : 0 ≤ 2+2*⟪X i,X j⟫ - (⟪X i,X k⟫+⟪X j,X k⟫)^2 := by
    rw [sq_abs, inner_add_left, hy.2 k, mul_one, norm_add_sq_real, hy.2 i, hy.2 j] at ha
    linarith only [ha]
  have hq : 0 ≤ 2-2*⟪X i,X j⟫ - (⟪X i,X k⟫-⟪X j,X k⟫)^2 := by
    rw [sq_abs, inner_sub_left, hy.2 k, mul_one, norm_sub_sq_real, hy.2 i, hy.2 j] at hs
    linarith only [hs]
  by simpa only [Refl.guard, ← chord hy] using neg_nonpos.mpr (mul_nonneg hp hq)

theorem raw_symm (D : Record) (a z r s t : ℝ) :
    D.raw a z r s t = D.raw a z s r t :=
  have he : ∀ u v p q, D.polyLin ((u+v)/2) ((u-v)/2) p q =
      D.polyLin ((v+u)/2) ((v-u)/2) p q := fun u v p q => by
    simp only [Record.polyLin, Record.polyTerm, angle, add_comm v u,
      show ((v-u)/2)^2 = ((u-v)/2)^2 from by ring]
  by
    simp only [Record.raw, he (1-r^2/2) (1-s^2/2)]
    ring

theorem blend_symm (D E : Record) (a b z r s t : ℝ) :
    blend D E a b z r s t = blend D E a b z s r t :=
  congrArg₂ (· + ·) (congrArg ((b-t) * ·) (raw_symm D a z r s t))
    (congrArg ((t-a) * ·) (raw_symm E a z r s t))

theorem guarded_point {D E : Record} {a b z : ℚ} (hw : GapQ D E (55/49) (5/7) a b z)
    {X : Configuration} (hy : Admissible X) (hc : Marked.Cap X) {i j k : Label}
    (_hi : i ≠ k) (hj : j ≠ k) (h : ⟪X i,X k⟫ ≤ 37/100)
    (hl : (a:ℝ) ≤ ⟪X i,X j⟫) (hu : ⟪X i,X j⟫ ≤ b) :
    0 < blend D E a b z ‖X i-X k‖ ‖X j-X k‖ ⟪X i,X j⟫ :=
  have hr : ((55/49:ℚ):ℝ) ≤ ‖X i-X k‖ := by
    push_cast
    nlinarith only [h, chord hy i k, norm_nonneg (X i-X k)]
  have hs : ((5/7:ℚ):ℝ) ≤ ‖X j-X k‖ := by
    push_cast
    nlinarith only [hc j k hj, chord hy j k, norm_nonneg (X j-X k)]
  hw _ _ _ hr (chord_upper hy i k) hs (chord_upper hy j k) hl hu (guard_of_unit hy i j k)

theorem guarded_band {D E : Record} {a b z : ℚ} (hw : GapQ D E (55/49) (5/7) a b z)
    (ha : -1 < (a:ℝ)) (hb : (b:ℝ) < 1) (hz : (z:ℝ)^2*(2-2*a) ≤ 1) :
    FreeBand a b :=
  fun X hy hs he hc i j hij hn hl hu =>
    no_blend D E hy hs he hij ha hb hl hu fun k hk =>
      let ⟨hi,hj⟩ := mem_rest hk
      have hbnd : 0 < blend D E a b z ‖X i-X k‖ ‖X j-X k‖ ⟪X i,X j⟫ :=
        if h1 : ⟪X i,X k⟫ ≤ 37/100 then guarded_point hw hy hc hi hj h1 hl hu
        else
          have h2 : ⟪X j,X k⟫ ≤ 37/100 := le_of_not_gt fun h2 =>
            have hm : k ∈ Queue.both X i j :=
              mem_filter.mpr ⟨mem_univ _,⟨hi,(not_le.mp h1).le⟩,hj,h2.le⟩
            (notMem_empty k) ((card_eq_zero.mp hn) ▸ hm)
          have hji : ⟪X j,X i⟫ = ⟪X i,X j⟫ := real_inner_comm _ _
          have hp := guarded_point hw hy hc hj hi h2 (hl.trans_eq hji.symm) (hji.trans_le hu)
          by simpa only [hji, blend_symm D E _ _ _ ‖X j-X k‖] using hp
      blend_positive D E hy hij hk ha hl hu hb hz hbnd


structure GuardedChecks : Prop where
  row0 : GapQ free0.cert free1.cert (55/49) (5/7) (-2/25) (-342857143/10000000000) (68041381743977/100000000000000)
  row1 : GapQ free1.cert free2.cert (55/49) (5/7) (-342857143/10000000000) (57142857/5000000000) (8691100102601/12500000000000)
  row2 : GapQ free2.cert free3.cert (55/49) (5/7) (57142857/5000000000) (571428571/10000000000) (71118235833447/100000000000000)
  row3 : GapQ free3.cert free4.cert (55/49) (5/7) (571428571/10000000000) (1028571429/10000000000) (36410954061893/50000000000000)
  row4 : GapQ free4.cert free5.cert (55/49) (5/7) (1028571429/10000000000) (742857143/5000000000) (2986167686627/4000000000000)
  row5 : GapQ free5.cert free6.cert (55/49) (5/7) (742857143/5000000000) (1942857143/10000000000) (38316064586781/50000000000000)
  row6 : GapQ free6.cert free7.cert (55/49) (5/7) (1942857143/10000000000) (6/25) (9847012363351/12500000000000)
  row7 : GapQ free7.cert free8.cert (55/49) (5/7) (6/25) (2857142857/10000000000) (81110710565381/100000000000000)
  row8 : GapQ free8.cert free9.cert (55/49) (5/7) (2857142857/10000000000) (1657142857/5000000000) (8366600265257/10000000000000)
  row9 : GapQ free9.cert free10.cert (55/49) (5/7) (1657142857/5000000000) (3771428571/10000000000) (86479086941947/100000000000000)
  row10 : GapQ free10.cert free11.cert (55/49) (5/7) (3771428571/10000000000) (4228571429/10000000000) (22399111220129/25000000000000)
  row11 : GapQ free11.cert free12.cert (55/49) (5/7) (4228571429/10000000000) (2342857143/5000000000) (18615441265011/20000000000000)
  row12 : GapQ free12.cert free13.cert (55/49) (5/7) (2342857143/5000000000) (5142857143/10000000000) (96997949210503/100000000000000)
  row13 : GapQ free13.cert free14.cert (55/49) (5/7) (5142857143/10000000000) (14/25) (10145993124067/10000000000000)

theorem central_guarded_bands (check : GuardedChecks) : FreeBand ((-2/25:ℚ):ℝ) ((14/25:ℚ):ℝ) :=
  (band_join (band_join (band_join (guarded_band check.row0 (by norm_num) (by norm_num) (by norm_num))
    (band_join (guarded_band check.row1 (by norm_num) (by norm_num) (by norm_num))
    (guarded_band check.row2 (by norm_num) (by norm_num) (by norm_num))))
    (band_join (band_join (guarded_band check.row3 (by norm_num) (by norm_num) (by norm_num))
    (guarded_band check.row4 (by norm_num) (by norm_num) (by norm_num)))
    (band_join (guarded_band check.row5 (by norm_num) (by norm_num) (by norm_num))
    (guarded_band check.row6 (by norm_num) (by norm_num) (by norm_num)))))
    (band_join (band_join (guarded_band check.row7 (by norm_num) (by norm_num) (by norm_num))
    (band_join (guarded_band check.row8 (by norm_num) (by norm_num) (by norm_num))
    (guarded_band check.row9 (by norm_num) (by norm_num) (by norm_num))))
    (band_join (band_join (guarded_band check.row10 (by norm_num) (by norm_num) (by norm_num))
    (guarded_band check.row11 (by norm_num) (by norm_num) (by norm_num)))
    (band_join (guarded_band check.row12 (by norm_num) (by norm_num) (by norm_num))
    (guarded_band check.row13 (by norm_num) (by norm_num) (by norm_num))))))

theorem central_guarded (check : GuardedChecks) {X : Configuration}
    (hy : Admissible X) (hs : Gap.Stationary X) (he : energy X ≤ 120.08446745) (hc : Marked.Cap X) :
    Marked.Central X :=
  fun i j hij hn =>
    if hl : ⟪X i,X j⟫ < -8/100 then .inl hl
    else .inr (lt_of_not_ge fun hu =>
      central_guarded_bands check X hy hs he hc i j hij hn (by norm_num; linarith) (by norm_num; linarith))

#print axioms central_guarded
end Thomson18.Anchors
