import T18.GraphBoundsPoleShares
import T18.GraphBoundsPoleCost
import T18.GraphBoundsPoleFeatures
import T18.GraphBoundsSymmetry
import T18.GraphBoundsPoleUni3
import T18.GraphBoundsPoleUni7

/- GraphBoundsPoleNet -/
noncomputable section
namespace Thomson18.Crossing.Star
open Finset CAP.Wsos CAP.ThreePoint
open scoped RealInnerProductSpace

open Labelled

variable {Y : Configuration} {d : Bool} {i j k : Label}

def net (d : Bool) (Y : Configuration) := adjusted Y (roots d Y) (action d Y)

theorem net_nonneg (d : Bool) (ha : Admissible Y) (hs : Gap.Stationary Y) (i : Label) :
    0 ≤ ∑ j, ∑ k, net d Y i j k := by
  simpa only [net,adjusted,sum_sub_distrib,force_zero hs,sub_zero] using roots_nonneg d ha i

theorem net_zero (d : Bool) (Y : Configuration) (i : Label) : net d Y i i i = 0 :=
  sub_eq_zero.mpr ((roots_coin d Y i i).1.trans (force_coincident Y (action d Y) i i).1.symm)

theorem net_pair (d : Bool) (ha : Admissible Y) (hn : i ≠ j) :
    diagonal (net d Y) i j =
      kernel d i j j ⟪Y i,Y j⟫ ⟪Y i,Y j⟫ 1 + kernel d j i i ⟪Y i,Y j⟫ ⟪Y i,Y j⟫ 1 -
      ((weight d i j ⟪Y i,Y j⟫ + weight d j i ⟪Y i,Y j⟫) *
          ((1 + ⟪Y i,Y j⟫) * ‖Y i-Y j‖⁻¹ / 2)) := by
  simp only [diagonal,net,adjusted,(roots_coin d Y i j).1,(roots_coin d Y i j).2,
    (roots_coin d Y j i).1,(roots_coin d Y j i).2,(force_coincident Y (action d Y) i j).1,
    (force_coincident Y (action d Y) i j).2,(force_coincident Y (action d Y) j i).1,
    (force_coincident Y (action d Y) j i).2,roots_diag d ha,force_pair ha _ hn,
    force_pair ha _ hn.symm,action,norm_sub_rev (Y j) (Y i),real_inner_comm (Y i) (Y j)]; ring

theorem pair_control (hs : Panel d Y) (i j : Label) (hn : i ≠ j) :
    allocated (net d Y) (posted d Y) i j + 2 * shifted d Y i j ≤ ‖Y i-Y j‖⁻¹ :=
  have hp := hs.pair_bound i j hn
  have hr : (univ.filter fun k : Label => i ≠ k ∧ j ≠ k) = rest i j :=
    ext fun k => by simp only [mem_filter,mem_univ,true_and,mem_rest]
  by
    rw [allocated,←sum_filter,hr,net_pair d hs.adm hn,shifted,if_neg hn]
    simp only [posted,amount_sum d hn,corrected]
    rw [price_bill d i j hn] at hp
    linarith only [hp]

def approximate (d : Bool) (i j : Label) (u v w : ℝ) :=
  (w-u*v)*weight d i j u * cube d v - Price.mag (lin d i j)*err d

def upper (d : Bool) (i j k : Label) (u v w : ℝ) :=
  kernel d i j k u v w - (approximate d i j u v w + approximate d i k v u w)/2

def test (d : Bool) (i j k : Label) (u v w : ℝ) :=
  amount d i j u k + amount d i k v j + amount d j k w i -
    2 * (upper d i j k u v w + upper d j i k u w v + upper d k i j v w u)

def Good (d : Bool) (i j k : Label) : Prop :=
  ∀ u ∈ interval d (pair d i j), ∀ v ∈ interval d (pair d i k), ∀ w ∈ interval d (pair d j k),
    0 ≤ 1 + 2*u*v*w - u^2 - v^2 - w^2 → C d i j k ≤ test d i j k u v w

def FourTests (d : Bool) := ∀ i j k, Distinct3 i j k → Good d i j k

private theorem tangent_le {Y : Configuration} (ha : Admissible Y) (i j k : Label) :
    |tangentProduct Y i j k| ≤ 1 :=
  have hu : |⟪Y i,Y j⟫| ≤ 1 := by simpa only [ha.2,one_mul] using abs_real_inner_le_norm (Y i) (Y j)
  have hv : |⟪Y i,Y k⟫| ≤ 1 := by simpa only [ha.2,one_mul] using abs_real_inner_le_norm (Y i) (Y k)
  have hp : ⟪Y i,Y j⟫^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hu 2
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


theorem approximate_le (hs : Panel d Y) (hij : i ≠ j) (hik : i ≠ k) :
    approximate d i j ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ ≤ directed Y (action d Y) i j k :=
  have hw : |weight d i j ⟪Y i,Y j⟫| ≤ Price.mag (lin d i j) := by
    rw [weight,abs_neg]; exact Price.poly_abs _ (coord_bound hs.adm hs.boxes hij)
  by rw [directed,if_pos hij]; exact price_loss hw (tangent_le hs.adm i j k) (hs.derivative i k hik)

theorem net_le (hs : Panel d Y) (hij : i ≠ j) (hik : i ≠ k) :
    net d Y i j k ≤ upper d i j k ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ :=
  have ha := approximate_le hs hij hik
  have hb := approximate_le hs hik hij
  have hb' : approximate d i k ⟪Y i,Y k⟫ ⟪Y i,Y j⟫ ⟪Y j,Y k⟫ ≤ directed Y (action d Y) i k j :=
    by rw [real_inner_comm (Y k) (Y j)]; exact hb
  sub_le_sub le_rfl (div_le_div_of_nonneg_right (add_le_add ha hb') (by norm_num))

theorem triple_bound (hs : Panel d Y) (hf : FourTests d) (i j k : Label) (hd : Distinct3 i j k) :
    C d i j k ≤ Labelled.tri (net d Y) (posted d Y) i j k :=
  have h₁ := net_le hs hd.1 hd.2.1
  have h₂ : net d Y j i k ≤ upper d j i k ⟪Y i,Y j⟫ ⟪Y j,Y k⟫ ⟪Y i,Y k⟫ :=
    by rw [real_inner_comm (Y j) (Y i)]; exact net_le hs hd.1.symm hd.2.2
  have h₃ : net d Y k i j ≤ upper d k i j ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ ⟪Y i,Y j⟫ :=
    by rw [real_inner_comm (Y k) (Y i),real_inner_comm (Y k) (Y j)]
       exact net_le hs hd.2.1.symm hd.2.2.symm
  have htot := add_le_add (add_le_add h₁ h₂) h₃
  have ht := hf i j k hd _ (hs.boxes i j hd.1) _ (hs.boxes i k hd.2.1) _
    (hs.boxes j k hd.2.2) (Labelled.gram_nonneg (hs.adm.2 i) (hs.adm.2 j) (hs.adm.2 k))
  ht.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left htot (by norm_num)))

theorem bound (hr : radial_tests d) (hf : FourTests d) (hy : Queue.Competitive Y)
    (hp : Posted d Y) : target d ≤ energy Y :=
  have hv := panel hy.1 hp hr
  have hk (i j : Label) (hn : i ≠ j) :
      K (net d Y) (posted d Y) (shifted d Y) (fun _ _ => 0) i j ≤ ‖Y i-Y j‖⁻¹ + 0 :=
    by simpa only [K,sub_zero,add_zero] using pair_control hv i j hn
  have h := Labelled.compare (loss := fun _ _ => 0) (net_nonneg d hy.1 hy.2.1)
    (shifted_nonneg d hy.1) (triple_bound hv hf) hk
  by simpa only [Labelled.lower,net_zero,sum_const_zero,shifted_zero,off_zero,zero_div,sub_zero,
    add_zero,total d] using h

end Thomson18.Crossing.Star


end
/- GraphBoundsPoleKernel -/

/-! Rational circuit for each marked-star triple. The visible products
and both affine normalizations are kept separately. -/
noncomputable section
namespace Thomson18.Crossing.Star.Code
open Finset CAP.Wsos
open Price.Code (total_val leg leg_val gramE gramE_val cheb cheb_val table table_val dyad dyad_val
  absTable absTable_val circle circle_val)
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000


def span (d : Bool) (p : Fin 3) : Bern.Span :=
  ⟨if d = true ∧ p = 0 then 370 else -1000, if d = false ∧ p = 1 then 370 else 744⟩

theorem span_pos (d : Bool) (p : Fin 3) : 0 < Bern.width (span d p) :=
  (by decide +kernel : ∀ d p, 0 < Bern.width (span d p)) d p

theorem span_in {d : Bool} {p : Fin 3} {u : ℝ} (h : u ∈ interval d p) :
    (span d p).contains u :=
  have he : p = 0 ∨ p = 1 ∨ p = 2 := (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) p
  by rcases he with rfl|rfl|rfl <;> cases d <;>
       norm_num [interval,hi,lo,span,Bern.Span.contains,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide] at h ⊢ <;>
       constructor <;> linarith only [h.1,h.2]

structure E where
  t : R
  q : R
  s : R

def valid (d : Bool) (p : Fin 3) (u : E) (x y z : ℝ) :=
  u.q.val x y z = coord (u.t.val x y z) ∧ u.s.val x y z = narrow d p (u.t.val x y z)

def point (d : Bool) (p : Fin 3) (s : R) : E :=
  let t := R.divide (R.int (span d p).l + R.int (Bern.width (span d p))*s) 1000
  let q := if d = true ∧ p = 0 then R.divide (R.nat 249 + R.nat 187*s) 436
           else if d = false ∧ p = 1 then R.divide (R.nat 685*s) 436 - R.nat 1
           else R.nat 2*s - R.nat 1
  ⟨t,q,R.nat 2*s-R.nat 1⟩

theorem point_value (d : Bool) (p : Fin 3) (s : R) (x y z : ℝ) :
    (point d p s).t.val x y z = Bern.arg (span d p) (s.val x y z) := by
  simp only [point,R.val_div _ _ (by decide : 0 < 1000),R.val_add,R.val_int,R.val_mul,
    Nat.cast_ofNat,Bern.arg]

theorem point_valid (d : Bool) (p : Fin 3) (s : R) (x y z : ℝ) :
    valid d p (point d p s) x y z :=
  have he : p = 0 ∨ p = 1 ∨ p = 2 := (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) p
  by
    rw [valid,point_value]
    rcases he with rfl|rfl|rfl <;> cases d <;> norm_num [point,
      R.val_div _ _ (by decide : 0 < 1000),R.val_div _ _ (by decide : 0 < 436),
      Bern.arg,Bern.width,span,lo,hi,narrow,coord,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide] <;> constructor <;> ring

def zoneBase (d : Bool) (i j : Fin 3) (u : R) :=
  Price.Code.total 16 fun l => gramE (zmat d l) i j * leg u (l.val+1)

theorem zoneBase_val (d : Bool) (i j : Fin 3) (u : R) (x y z : ℝ) :
    (zoneBase d i j u).val x y z = zBase d i j (u.val x y z) := by
  simp only [zoneBase,zBase,total_val,R.val_mul,gramE_val,leg_val]

def zone (d : Bool) (i j : Fin 3) (u : R) :=
  zoneBase d i j u + R.divide (zoneBase d i i (R.nat 1) + zoneBase d j j (R.nat 1)) 34

theorem zone_val (d : Bool) (i j : Fin 3) (u : R) (x y z₀ : ℝ) :
    (zone d i j u).val x y z₀ = z d i j (u.val x y z₀) := by
  simp only [zone,z,R.val_add,R.val_div _ _ (by decide : 0 < 34),zoneBase_val,R.val_nat,
    Nat.cast_ofNat,Nat.cast_one]

def feature (d : Bool) (i j : Label) (k : Fin 11) (u : E) (a : Fin 12) :=
  if i = j then R.nat 0
  else if a.val < width i k then cheb u.q a.val
  else if k.val ≤ 3 ∧ a.val = width i k ∧ flag d i j then R.nat 1 else R.nat 0

theorem feature_val {d : Bool} {i j : Label} (k : Fin 11) {u : E} (b : Fin 12)
    {x y z : ℝ} (h : valid d (pair d i j) u x y z) :
    (feature d i j k u b).val x y z = row d i j k (u.t.val x y z) b := by
  simp only [feature,row,apply_ite (fun a : R => a.val x y z),
    R.val_nat,cheb_val,Nat.cast_zero,Nat.cast_one,h.1]

def kernelCode (d : Bool) (i j h : Label) (u v : E) (w : R) :=
  Price.Code.total 11 fun k =>
    (Price.Code.total 12 fun b => (Price.Code.total 12 fun a =>
      feature d i j k u a * gramE (factor d i k) a b) * feature d i h k v b) *
        circle u.t v.t w k.val

theorem kernel_val {d : Bool} {i j h : Label} {u v : E} (w : R) {x y z : ℝ}
    (hu : valid d (pair d i j) u x y z) (hv : valid d (pair d i h) v x y z) :
    (kernelCode d i j h u v w).val x y z =
      kernel d i j h (u.t.val x y z) (v.t.val x y z) (w.val x y z) := by
  simp only [kernelCode,kernel,term,total_val,R.val_mul,gramE_val,feature_val _ _ hu,
    feature_val _ _ hv,circle_val,sum_mul]
end Thomson18.Crossing.Star.Code


end
/- GraphBoundsPoleCode -/
noncomputable section
namespace Thomson18.Crossing.Star.Code
open Finset CAP.Wsos
open Price.Code (total_val leg leg_val gramE gramE_val cheb cheb_val table table_val dyad dyad_val
  absTable absTable_val circle circle_val)
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000


variable {d : Bool} {i j k : Label} {u v w : E} {x y z₀ : ℝ}

theorem valid_flip (hu : valid d (pair d i j) u x y z₀) :
    valid d (pair d j i) u x y z₀ := by rw [pair_symm d j i]; exact hu

def correctedCode (d : Bool) (i j : Label) (u : E) :=
  table (radCoef d (pair d i j)) u.q - dyad (radErr d (pair d i j)) -
    kernelCode d i j j u u (R.nat 1) - kernelCode d j i i u u (R.nat 1)

theorem corrected_val (h : valid d (pair d i j) u x y z₀) :
    (correctedCode d i j u).val x y z₀ = corrected d i j (u.t.val x y z₀) := by
  simp only [correctedCode,corrected,radial,R.val_sub,table_val,dyad_val,kernel_val _ h h,
    kernel_val _ (valid_flip h) (valid_flip h),R.val_nat,Nat.cast_one,Int.cast_natCast,h.1]

def amountCode (d : Bool) (i j : Label) (u : E) (k : Label) :=
  if i = 0 ∨ j = 0 then
    let n := (if pair d i j = 0 then R.nat 1 else R.nat 0)
    let delta := if k ∈ cluster d then -(R.nat 17 - R.nat (number d) - (R.nat 1-n)) else
      R.nat (number d) - n
    R.divide (correctedCode d i j u - zone d 2 (pair d i j) u.t +
      delta * table (0 :: if pair d i j = 0 then linA d else linB d) u.s) 16
  else if k = 0 then
    table (0::linH d) u.q + zone d 1 1 u.t - zone d (site d i) (site d j) u.t
  else R.divide (correctedCode d i j u - table (0::linH d) u.q - zone d 1 1 u.t) 15

theorem amount_val (k : Label) (h : valid d (pair d i j) u x y z₀) :
    (amountCode d i j u k).val x y z₀ = amount d i j (u.t.val x y z₀) k := by
  simp only [amountCode,amount,ordinary,perturb,apply_ite (fun a : R => a.val x y z₀),
    R.val_div _ _ (by decide : 0 < 16),R.val_div _ _ (by decide : 0 < 15),
    R.val_sub,R.val_add,R.val_neg,R.val_mul,R.val_nat,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_zero,zone_val,corrected_val h,table_val,h.1,h.2]

def loss (d : Bool) (i j : Label) (u v : E) (w : R) :=
  (w-u.t*v.t) * (-(table (lin d i j) u.q)) * table (invCoef d) v.q -
    absTable (lin d i j) * dyad (invErr d)

theorem loss_val (w : R) (hu : valid d (pair d i j) u x y z₀)
    (hv : valid d (pair d i k) v x y z₀) :
    (loss d i j u v w).val x y z₀ =
      approximate d i j (u.t.val x y z₀) (v.t.val x y z₀) (w.val x y z₀) := by
  simp only [loss,approximate,weight,cube,err,R.val_sub,R.val_mul,R.val_neg,
    dyad_val,Int.cast_natCast,table_val,absTable_val,hu.1,hv.1]

def upperCode (d : Bool) (i j k : Label) (u v : E) (w : R) :=
  kernelCode d i j k u v w - R.divide (loss d i j u v w + loss d i k v u w) 2

theorem upper_val (w : R) (hu : valid d (pair d i j) u x y z₀)
    (hv : valid d (pair d i k) v x y z₀) :
    (upperCode d i j k u v w).val x y z₀ =
      upper d i j k (u.t.val x y z₀) (v.t.val x y z₀) (w.val x y z₀) := by
  simp only [upperCode,upper,R.val_sub,R.val_add,R.val_div _ _ (by decide : 0 < 2),
    kernel_val _ hu hv,loss_val _ hu hv,loss_val _ hv hu,Nat.cast_ofNat]

def triple (d : Bool) (i j k : Label) (u v w : E) :=
  amountCode d i j u k + amountCode d i k v j + amountCode d j k w i -
    R.nat 2 * (upperCode d i j k u v w.t + upperCode d j i k u w v.t +
      upperCode d k i j v w u.t) - dyad (cost d (typ d i j k))

theorem triple_val (hu : valid d (pair d i j) u x y z₀)
    (hv : valid d (pair d i k) v x y z₀) (hw : valid d (pair d j k) w x y z₀) :
    (triple d i j k u v w).val x y z₀ =
      test d i j k (u.t.val x y z₀) (v.t.val x y z₀) (w.t.val x y z₀) - C d i j k := by
  simp only [triple,test,C,R.val_sub,R.val_add,R.val_mul,R.val_nat,
    amount_val _ hu,amount_val _ hv,amount_val _ hw,
    upper_val _ hu hv,upper_val _ (valid_flip hu) hw,upper_val _ (valid_flip hv) (valid_flip hw),
    dyad_val,Nat.cast_ofNat,Int.cast_natCast]

def program (d : Bool) (i j k : Label) :=
  triple d i j k (point d (pair d i j) (R.onevar 0)) (point d (pair d i k) (R.onevar 1))
    (point d (pair d j k) (R.onevar 2))

theorem program_val (d : Bool) (i j k : Label) (x y z₀ : ℝ) :
    (program d i j k).val x y z₀ =
      test d i j k (Bern.arg (span d (pair d i j)) x) (Bern.arg (span d (pair d i k)) y)
        (Bern.arg (span d (pair d j k)) z₀) - C d i j k :=
  have he := triple_val (point_valid d (pair d i j) (R.onevar 0) x y z₀)
    (point_valid d (pair d i k) (R.onevar 1) x y z₀) (point_valid d (pair d j k) (R.onevar 2) x y z₀)
  by rw [point_value,point_value,point_value,R.val_var,R.val_var,R.val_var] at he; exact he

theorem certified {P : CAP.Bernstein.Params} {A D s : ℕ}
    (hd : 0 < s) (h : (program d i j k).agreesR P A s = true)
    (hc : Bern.ConeOK P D s (span d (pair d i j)) (span d (pair d i k)) (span d (pair d j k)))
    (hs : Bern.Sign P A D) : Good d i j k :=
  fun x hx y hy z hz he =>
    let ⟨hc',wx,wy,wz,ha⟩ := hc
    let ⟨hx',ex⟩ := Bern.Span.param wx (span_in hx)
    let ⟨hy',ey⟩ := Bern.Span.param wy (span_in hy)
    let ⟨hz',ez⟩ := Bern.Span.param wz (span_in hz)
    have hdet := Bern.negDet_le hc' ha
      (x := (span d (pair d i j)).coord x) (y := (span d (pair d i k)).coord y)
      (z := (span d (pair d j k)).coord z) (by rw [ex,ey,ez]; exact he)
    have h₀ := div_nonneg (hs _ _ _ hx' hy' hz' hdet) (Nat.cast_nonneg (α := ℝ) s)
    have h₁ := h₀.trans_eq (R.agreesR_sound hd h _ _ _).symm
    sub_nonneg.mp (by simpa only [program_val,ex,ey,ez] using h₁)
end Thomson18.Crossing.Star.Code


end
/- GraphBoundsPoleShape -/

/-! Symmetry of the marked-star comparison. -/
noncomputable section
namespace Thomson18.Crossing.Star
open Finset CAP.Wsos CAP.ThreePoint
open scoped RealInnerProductSpace

open Labelled
set_option maxHeartbeats 10000000
set_option maxRecDepth 25000
variable {d : Bool}

theorem term_symm (d : Bool) (i j k : Label) (a : Fin 11) (x y z : ℝ) :
    term d i j k a x y z = term d i k j a y x z :=
  have h (r s : Fin 12) : Labelled.gram (factor d i a) 48 r s =
      Labelled.gram (factor d i a) 48 s r :=
    by simpa using (gram_psd (factor d i a) 48).isHermitian.apply s r
  by
    rw [term,term,Price.q_symm x y z,Finset.sum_comm]
    exact congrArg (· * _) (sum_congr rfl fun b _ =>
      sum_congr rfl fun c _ => by rw [h b c]; ring)

theorem kernel_symm (d : Bool) (i j k : Label) (x y z : ℝ) :
    kernel d i j k x y z = kernel d i k j y x z :=
  sum_congr rfl fun _ _ => term_symm _ _ _ _ _ _ _ _

theorem upper_symm (d : Bool) (i j k : Label) (x y z : ℝ) :
    upper d i j k x y z = upper d i k j y x z := by
  rw [upper,upper,kernel_symm d i j k,add_comm]

theorem typ12 : ∀ d (i j k : Label), typ d i j k = typ d j i k := by decide +kernel
theorem typ23 : ∀ d (i j k : Label), typ d i j k = typ d i k j := by decide +kernel

theorem test12 (d : Bool) (i j k : Label) (x y z : ℝ) :
    test d i j k x y z = test d j i k x z y := by
  rw [test,test,amount_symm d i j k,upper_symm d k i j]; ring

theorem test23 (d : Bool) (i j k : Label) (x y z : ℝ) :
    test d i j k x y z = test d i k j y x z := by
  rw [test,test,amount_symm d j k i,upper_symm d i j k]; ring

theorem swap12 {i j k : Label} (h : Good d j i k) : Good d i j k :=
  fun x hx y hy z hz hd =>
    have h' := h x (by rw [pair_symm d j i]; exact hx) z hz y hy (by linarith only [hd])
    by rw [test12,C,typ12 d i j k]; exact h'

theorem swap23 {i j k : Label} (h : Good d i k j) : Good d i j k :=
  fun x hx y hy z hz hd =>
    have h' := h y hy x hx z (by rw [pair_symm d k j]; exact hz) (by linarith only [hd])
    by rw [test23,C,typ23 d i j k]; exact h'

variable {i j k a b c : Label}

def Same (i a : Label) := i = 0 ↔ a = 0

instance (i a : Label) : Decidable (Same i a) := by unfold Same; infer_instance

def Match (d : Bool) (i j k a b c : Label) :=
  Same i a ∧ Same j b ∧ Same k c ∧
  pair d i j = pair d a b ∧ pair d i k = pair d a c ∧ pair d j k = pair d b c ∧
  typ d i j k = typ d a b c ∧
  (0 ∈ ([i,j,k] : List Label) →
    site d i = site d a ∧ site d j = site d b ∧ site d k = site d c ∧
    (i ∈ cluster d ↔ a ∈ cluster d) ∧ (j ∈ cluster d ↔ b ∈ cluster d) ∧
    (k ∈ cluster d ↔ c ∈ cluster d))

instance (d : Bool) (i j k a b c : Label) : Decidable (Match d i j k a b c) :=
  by unfold Match; infer_instance

theorem classify : ∀ d (i j k : Label), i < j → j < k →
    Match d i j k 0 1 2 ∨ Match d i j k 0 1 8 ∨ Match d i j k 0 8 9 ∨ Match d i j k 1 2 3 :=
  by decide +kernel

theorem root_congr (hij : i ≠ j) (hik : i ≠ k) (hab : a ≠ b) (hac : a ≠ c)
    (hi : Same i a) (hj : Same j b) (hk : Same k c) (hx : pair d i j = pair d a b)
    (hy : pair d i k = pair d a c) (x y z : ℝ) :
    kernel d i j k x y z = kernel d a b c x y z := by
  have ff (l : Fin 11) : factor d i l = factor d a l :=
    funext fun _ => funext fun _ => by simp only [factor,show i = 0 ↔ a = 0 from hi]
  have fe {p q : Label} (h : Same p q) : (p == 0) = (q == 0) :=
    Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using (show p = 0 ↔ q = 0 from h))
  have hw (l : Fin 11) : width i l = width a l := by
    simp only [width,show i = 0 ↔ a = 0 from hi]
  have hf {p q : Label} (hp : Same p q) (h : pair d i p = pair d a q) :
      flag d i p = flag d a q := by
    simp only [flag,show i = 0 ↔ a = 0 from hi,fe hp,h]
  have hr {p q : Label} (hp : Same p q) (h : pair d i p = pair d a q)
      (e₁ : i ≠ p) (e₂ : a ≠ q) (l : Fin 11) (t : ℝ) (u : Fin 12) :
      row d i p l t u = row d a q l t u := by
    rw [row,row,if_neg e₁,if_neg e₂,hw,hf hp h]
  simp only [kernel,term,ff, hr hj hx hij hab, hr hk hy hik hac]

theorem upper_congr (hij : i ≠ j) (hik : i ≠ k) (hab : a ≠ b) (hac : a ≠ c)
    (hi : Same i a) (hj : Same j b) (hk : Same k c) (hx : pair d i j = pair d a b)
    (hy : pair d i k = pair d a c) (x y z : ℝ) :
    upper d i j k x y z = upper d a b c x y z := by
  simp only [upper,root_congr hij hik hab hac hi hj hk hx hy,approximate,weight,lin,
    show i = 0 ↔ a = 0 from hi,show j = 0 ↔ b = 0 from hj,show k = 0 ↔ c = 0 from hk,hx,hy]

theorem amount_congr (hij : i ≠ j) (hab : a ≠ b) (hi : Same i a) (hj : Same j b) (hk : Same k c)
    (hx : pair d i j = pair d a b) (hh : i = 0 ∨ j = 0 ∨ k = 0 →
      site d i = site d a ∧ site d j = site d b ∧ (k ∈ cluster d ↔ c ∈ cluster d)) (x : ℝ) :
    amount d i j x k = amount d a b x c :=
  have hx' := (pair_symm d j i).trans (hx.trans (pair_symm d a b))
  have hc : corrected d i j x = corrected d a b x := by
    rw [corrected,corrected,root_congr hij hij hab hab hi hj hj hx hx,
      root_congr hij.symm hij.symm hab.symm hab.symm hj hi hi hx' hx',hx]
  if h : i = 0 ∨ j = 0 ∨ k = 0 then
    have ⟨h₁,h₂,h₃⟩ := hh h
    by simp only [amount,show i = 0 ↔ a = 0 from hi,show j = 0 ↔ b = 0 from hj,
      show k = 0 ↔ c = 0 from hk,hc,hx,h₁,h₂,h₃]
  else
    have ⟨h₁,h₂,h₃⟩ := (not_or.mp h).imp id not_or.mp
    by simp only [amount,h₁,h₂,h₃,mt (show i = 0 ↔ a = 0 from hi).mpr h₁,mt (show j = 0 ↔ b = 0 from hj).mpr h₂,mt (show k = 0 ↔ c = 0 from hk).mpr h₃,
      false_or,ite_false,hc]

theorem matched (h : Match d i j k a b c) (hd : Distinct3 i j k) (he : Distinct3 a b c)
    (hp : Good d a b c) : Good d i j k :=
  have ⟨hi,hj,hk,hx,hy,hz,ht,hsite⟩ := h
  have hx' := (pair_symm d j i).trans (hx.trans (pair_symm d a b))
  have hy' := (pair_symm d k i).trans (hy.trans (pair_symm d a c))
  have hz' := (pair_symm d k j).trans (hz.trans (pair_symm d b c))
  have A := amount_congr hd.1 he.1 hi hj hk hx fun hn =>
    have ⟨x,y,_,_,_,w⟩ := hsite (by simpa [eq_comm] using hn)
    ⟨x,y,w⟩
  have B := amount_congr hd.2.1 he.2.1 hi hk hj hy fun hn =>
    have ⟨x,_,z,_,w,_⟩ := hsite (by simpa [eq_comm, or_left_comm, or_comm, or_assoc] using hn)
    ⟨x,z,w⟩
  have D := amount_congr hd.2.2 he.2.2 hj hk hi hz fun hn =>
    have ⟨_,y,z,w,_,_⟩ := hsite (by simpa [eq_comm,or_left_comm,or_comm,or_assoc] using hn)
    ⟨y,z,w⟩
  fun x h1 y h2 z h3 hdet =>
    have h' := hp x (hx ▸ h1) y (hy ▸ h2) z (hz ▸ h3) hdet
    by rw [C,ht,test,A,B,D,
        upper_congr hd.1 hd.2.1 he.1 he.2.1 hi hj hk hx hy,
        upper_congr hd.1.symm hd.2.2 he.1.symm he.2.2 hj hi hk hx' hz,
        upper_congr hd.2.1.symm hd.2.2.symm he.2.1.symm he.2.2.symm hk hi hj hy' hz']
       exact h'

structure Reps (d : Bool) : Prop where
  aa : Good d 0 1 2
  ab : Good d 0 1 8
  bb : Good d 0 8 9
  oo : Good d 1 2 3

theorem Reps.sorted (h : Reps d) (hij : i < j) (hjk : j < k) : Good d i j k :=
  have hd : Distinct3 i j k := ⟨hij.ne,(hij.trans hjk).ne,hjk.ne⟩
  by
    rcases classify d i j k hij hjk with e|e|e|e
    · exact matched e hd (by decide) h.aa
    · exact matched e hd (by decide) h.ab
    · exact matched e hd (by decide) h.bb
    · exact matched e hd (by decide) h.oo

theorem Reps.all (h : Reps d) : FourTests d :=
  fun _ _ _ hd => (lt_or_gt_of_ne hd.1).elim
    (fun hij => (lt_or_gt_of_ne hd.2.2).elim (h.sorted hij)
      (fun hkj => (lt_or_gt_of_ne hd.2.1).elim
        (fun hik => swap23 (h.sorted hik hkj))
        (fun hki => swap23 (swap12 (h.sorted hki hij)))))
    (fun hji => (lt_or_gt_of_ne hd.2.1).elim
      (fun hik => swap12 (h.sorted hji hik))
      (fun hki => (lt_or_gt_of_ne hd.2.2).elim
        (fun hjk => swap12 (swap23 (h.sorted hjk hki)))
        (fun hkj => swap12 (swap23 (swap12 (h.sorted hkj hji))))))

#print axioms Reps.all

end Thomson18.Crossing.Star


end
/- GraphBoundsPoleApply -/
noncomputable section
namespace Thomson18.Crossing.Star
open Finset CAP.Wsos CAP.ThreePoint
open scoped RealInnerProductSpace

open Queue DrawingCounts

variable {X : Configuration}

theorem radial_closed : ∀ d, radial_tests d
  | false => Uni3.bounds
  | true => Uni7.bounds

theorem arranged {d : Bool} {p : Label} {A : Finset Label}
    (hp : p ∉ A) (hn : A.card = number d)
    (hl : d = false → ∀ j, j ≠ p → j ∉ A → ⟪X p,X j⟫ ≤ 0.37)
    (hh : d = true → ∀ j ∈ A, 0.37 ≤ ⟪X p,X j⟫)
    (ha : Admissible X) (hc : Price.Cap X) :
    ∃ σ : Equiv.Perm Label, Posted d (X ∘ σ) :=
  let ⟨σ,hσ,he⟩ := arrange hp hn
  have near (j : Label) (hj : j ≠ 0) (h : site d j = 0) : σ j ∈ A :=
    have h₀ : σ j ≠ p := hσ ▸ σ.injective.ne hj
    by simpa [cls,h₀] using (he j).trans h
  have far (j : Label) (hj : j ≠ 0) (h : site d j = 1) : σ j ∉ A :=
    have h₀ : σ j ≠ p := hσ ▸ σ.injective.ne hj
    by simpa [cls,h₀] using (he j).trans h
  have star (j : Label) (hj : j ≠ 0) :
      ⟪X (σ 0), X (σ j)⟫ ∈ interval d (site d j) :=
    have hne : σ j ≠ p := hσ ▸ σ.injective.ne hj
    have h₁ := dot_lower ha p (σ j)
    have h₂ := hc p (σ j) hne.symm
    by
      rw [hσ]
      exact ⟨if h : d = true ∧ site d j = 0 then by
          rw [lo,if_pos h]; exact hh h.1 _ (near j hj h.2)
        else by rw [lo,if_neg h]; exact h₁,
        if h : d = false ∧ site d j = 1 then by
          rw [hi,if_pos h]; exact hl h.1 _ hne (far j hj h.2)
        else by rw [hi,if_neg h]; exact h₂⟩
  ⟨σ,fun i j hij =>
    if e : i = 0 then by
      subst i
      simpa only [pair,if_true,Function.comp_apply] using star j hij.symm
    else if e' : j = 0 then by
      subst j
      rw [pair_symm d]
      simpa only [pair,if_true,Function.comp_apply, real_inner_comm (X (σ i)) (X (σ 0))]
        using star i hij
    else
      have he' : pair d i j = 2 := by simp [pair,e,e']
      have ht : interval d 2 = Set.Icc (-1:ℝ) 0.744 :=
        by simp [interval,lo,hi,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
      by rw [he',ht]; exact ⟨dot_lower ha _ _,hc _ _ (σ.injective.ne hij)⟩⟩

theorem of_tests (hf : ∀ d, FourTests d) (hx : Competitive X)
    (hc : Price.Cap X) : ValenceSums X :=
  ⟨fun i A hi ha hh =>
      let ⟨σ,hσ⟩ := arranged (d := false) hi ha (fun _ => hh) (fun h => by contradiction) hx.1 hc
      (bound (radial_closed false) (hf false) (competitive_perm hx σ) hσ).trans_eq (perm_energy X σ),
   fun i A hi ha hh =>
      let ⟨σ,hσ⟩ := arranged (d := true) hi ha (fun h => by contradiction) (fun _ => hh) hx.1 hc
      (bound (radial_closed true) (hf true) (competitive_perm hx σ) hσ).trans_eq (perm_energy X σ)⟩

end Thomson18.Crossing.Star


end
