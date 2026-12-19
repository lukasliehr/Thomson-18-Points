import T18.HistogramPanel

noncomputable section
namespace Thomson18.Histogram
open scoped RealInnerProductSpace Classical
open Finset CAP.Wsos CAP.ThreePoint Labelled DrawingCounts DrawingCounts.Triple Crossing

variable {Y : Configuration} {i j k : Label} {r : Index}

private theorem tangent_le (ha : Admissible Y) (i j k : Label) :
    |tangentProduct Y i j k| ≤ 1 :=
  have hv : |⟪Y i,Y k⟫| ≤ 1 := by simpa only [ha.2,one_mul] using abs_real_inner_le_norm (Y i) (Y k)
  have hq : ⟪Y i,Y k⟫^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hv 2
  have hprod := mul_le_one₀ (sub_le_self (1:ℝ) (sq_nonneg ⟪Y i,Y j⟫))
    (sub_nonneg.mpr hq) (sub_le_self (1:ℝ) (sq_nonneg ⟪Y i,Y k⟫))
  have hdet := Labelled.gram_nonneg (ha.2 i) (ha.2 j) (ha.2 k)
  have hh : |tangentProduct Y i j k|^2 ≤ 1^2 := by
    rw [sq_abs,tangentProduct]
    linarith only [hprod,hdet]
  le_of_sq_le_sq hh zero_le_one

private theorem price_loss {F t C x d e : ℝ}
    (hF : |F| ≤ C) (ht : |t| ≤ 1) (he : |x-d| ≤ e) :
    t*F*x - C*e ≤ F * (d*t) :=
  have h1 : |t*F| ≤ C :=
    (abs_mul t F).le.trans ((mul_le_of_le_one_left (abs_nonneg F) ht).trans hF)
  have h2 : t*F*(x-d) ≤ C*e := (le_abs_self _).trans <|
    (abs_mul _ _).le.trans (mul_le_mul h1 he (abs_nonneg _) ((abs_nonneg _).trans h1))
  by linarith only [h2]

theorem approximate_le (hs : Panel r Y) (hij : i ≠ j) (hik : i ≠ k) :
    loss r (edge Y i j) (edge Y i k) ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ ≤
        directed Y (weight r Y) i j k :=
  have hw : |fn r (edge Y i j) ⟪Y i,Y j⟫| ≤ Trial.mass (rad r (edge Y i j)).st := by
    rw [fn,Trial.norm,Trial.mass,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (Price.poly_abs _ (inside (hs.boxes i j hij))) (by norm_num)
  by rw [Labelled.directed,if_pos hij]; exact price_loss hw (tangent_le hs.adm i j k) (hs.cube i k hik)

theorem upper_bound (hs : Panel r Y) (hij : i ≠ j) (hik : i ≠ k) :
    net r Y i j k ≤ mixed r (edge Y i j) (edge Y i k) ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ :=
  have ha := approximate_le hs hij hik
  have hb : loss r (edge Y i k) (edge Y i j) ⟪Y i,Y k⟫ ⟪Y i,Y j⟫ ⟪Y j,Y k⟫ ≤
      directed Y (weight r Y) i k j :=
    by rw [real_inner_comm (Y k) (Y j)]; exact approximate_le hs hik hij
  by
    rw [net,adjusted,raw,if_neg (not_or.mpr ⟨hij,hik⟩),mixed]
    exact sub_le_sub le_rfl (div_le_div_of_nonneg_right (add_le_add ha hb) (by norm_num))

theorem share_swap (r : Index) (a b c : Bool) (u : ℝ) :
    share r a b c u = share r a c b u :=
  congrArg (amount r a u / 16 + ·) (pay_flip (Prices.columns r) a b c u)

theorem mixed_swap (r : Index) (a b : Bool) (u v w : ℝ) :
    mixed r a b u v w = mixed r b a v u w := by
  rw [mixed,mixed,form_swap r a b,add_comm]

theorem swap12 {a b c : Bool} (h : TripleCheck r b a c) : TripleCheck r a b c :=
  fun x hx y hy z hz hd =>
    have he : estimate r a b c x y z = estimate r b a c y x z := by
      rw [estimate,estimate,share_swap r c a b,mixed_swap r a b]
      ring
    (h y hy x hx z hz (by linarith only [hd])).trans_eq he.symm

theorem swap23 {a b c : Bool} (h : TripleCheck r a c b) : TripleCheck r a b c :=
  fun x hx y hy z hz hd =>
    have he : estimate r a b c x y z = estimate r a c b x z y := by
      rw [estimate,estimate,share_swap r a b c,mixed_swap r b c]
      ring
    (h x hx z hz y hy (by linarith only [hd])).trans_eq he.symm

theorem Tests.all (h : Tests r) : ∀ a b c, TripleCheck r a b c
  | false,false,false => h.t0
  | false,false,true => h.t1
  | false,true,false => swap23 h.t1
  | true,false,false => swap12 (swap23 h.t1)
  | false,true,true => h.t2
  | true,false,true => swap12 h.t2
  | true,true,false => swap23 (swap12 h.t2)
  | true,true,true => h.t3

theorem triple_bound (hp : Panel r Y) (ht : Tests r)
    (i j k : Label) (hd : Distinct3 i j k) :
    Prices.floorVal (Prices.offers r) ≤ Labelled.tri (net r Y) (distribute r Y) i j k :=
  have h₁ := upper_bound hp hd.1 hd.2.1
  have h₂ : net r Y j i k ≤ mixed r (edge Y i j) (edge Y j k) ⟪Y i,Y j⟫ ⟪Y j,Y k⟫ ⟪Y i,Y k⟫ := by
    rw [real_inner_comm (Y j) (Y i),←edge_symm Y i j]
    exact upper_bound hp hd.1.symm hd.2.2
  have h₃ : net r Y k i j ≤ mixed r (edge Y i k) (edge Y j k) ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ ⟪Y i,Y j⟫ := by
    rw [real_inner_comm (Y k) (Y i),real_inner_comm (Y k) (Y j),←edge_symm Y i k,←edge_symm Y j k]
    exact upper_bound hp hd.2.1.symm hd.2.2.symm
  have hall := ht.all _ _ _ _ (hp.boxes i j hd.1) _ (hp.boxes i k hd.2.1) _
      (hp.boxes j k hd.2.2) (Labelled.gram_nonneg (hp.adm.2 i) (hp.adm.2 j) (hp.adm.2 k))
  have he := add_le_add (add_le_add h₁ h₂) h₃
  by
    simp only [Labelled.tri,distribute,edge_symm Y j k,edge_symm Y i j,edge_symm Y i k]
    exact hall.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left he (by norm_num)))

/-- The nine records reduce to 18 one-variable groups of three sign checks
and 36 triple tests. The change from coarse prices to strong prices leaves
these tests unchanged. -/
theorem local_terms (checks : Checks) {Y : Configuration} (hy : Admissible Y)
    (hs : Gap.Stationary Y) (hc : Crossing.Price.Cap Y) (hd : Degrees Y) :
    Prices.LocalTerms Y :=
  fun r =>
    let hp := of_tests hy hc (checks r)
    ⟨net r Y, distribute r Y, net_nonneg r hy hs, net_zero r Y,
      triple_bound hp (checks r), fun _ _ h => pair_bound hp hd h⟩

theorem trial (checks : Checks) {Y : Configuration} (hy : Admissible Y)
    (hs : Gap.Stationary Y) (hc : Crossing.Price.Cap Y) (hd : Degrees Y) :
    Cover.Trial Y := Prices.trial hy hd (local_terms checks hy hs hc hd)

#print axioms local_terms
#print axioms trial

end Thomson18.Histogram

