import T18.DrawingCountAssembly

/-! Exact affine test at three input products. A domain-specific
normalization maps each to [0,1] with the same axis order as the
Bernstein witness. -/
noncomputable section
namespace Thomson18.DrawingCounts.Triple.Trial.Code
open Finset CAP.Wsos Thomson18.Crossing
open Thomson18.Crossing.Price.Code (total total_val leg leg_val gramI gramE gramE_val cheb cheb_val
  table table_val dyad dyad_val absTable absTable_val circle circle_val)
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

@[simp] private theorem isgm : Trial.gm ≠ Trial.dH := by decide
@[simp] private theorem ishv : Trial.hv ≠ Trial.dH := by decide
@[simp] private theorem ishvm : Trial.hvm ≠ Trial.dH := by decide
@[simp] private theorem iswide : Trial.widemd ≠ Trial.dH := by decide

def span (r : Trial) (a : Bool) : Bern.Span :=
  if a then ⟨370,if r = .dH then 750 else 744⟩ else ⟨-1000,370⟩

theorem span_pos (r : Trial) (a : Bool) : 0 < Bern.width (span r a) := by
  cases r <;> cases a <;> decide +kernel

theorem span_in {r : Trial} {a : Bool} {u : ℝ} (h : u ∈ r.domain a) :
    (span r a).contains u := by
  cases r <;> cases a <;> norm_num [domain,hi,lo,cap,span,Bern.Span.contains] at h ⊢ <;>
    constructor <;> linarith only [h.1,h.2]

structure P where
  t : R
  q : R

def Valid (r : Trial) (a : Bool) (u : P) (x y z : ℝ) : Prop :=
  u.q.val x y z = r.scale a (u.t.val x y z)

def point (r : Trial) (a : Bool) (s : R) : P :=
  let t := if a then
    if r = .dH then R.divide (R.nat 37 + R.nat 38*s) 100
    else R.divide (R.nat 185 + R.nat 187*s) 500
    else R.divide (R.nat 137*s) 100 - R.nat 1
  ⟨t,R.nat 2*s-R.nat 1⟩

theorem point_val (r : Trial) (a : Bool) (s : R) (x y z : ℝ) :
    (point r a s).t.val x y z = Bern.arg (span r a) (s.val x y z) := by
  cases r <;> cases a <;> norm_num [point,R.val_div _ _ (by decide : 0 < 100),
    R.val_div _ _ (by decide : 0 < 500),span,Bern.arg,Bern.width] <;> ring

theorem point_valid (r : Trial) (a : Bool) (s : R) (x y z : ℝ) :
    Valid r a (point r a s) x y z := by
  rw [Valid,point_val]
  cases r <;> cases a <;> norm_num [point,Bern.arg,Bern.width,span,lo,hi,cap,scale] <;> ring

def zCode (u : R) : List ℤ → ℕ → R
  | [],_ => R.nat 0
  | k::ks,n => R.divide (R.int (k*k)) (4^49)*leg u n + zCode u ks (n+1)

theorem z_val (u : R) (x y z : ℝ) : ∀ ks n,
    (zCode u ks n).val x y z = zonal ks n (u.val x y z)
  | [],_ => by simp [zCode,zonal]
  | k::ks,n => by
    rw [zCode,zonal,R.val_add,R.val_mul,R.val_div _ _ (by decide : 0 < 4^49),R.val_int,
      Int.cast_mul,Nat.cast_pow,Nat.cast_ofNat,leg_val,z_val u x y z ks (n+1)]

def gramCode {m : ℕ} [NeZero m] (M : Matrix (Fin m) (Fin m) ℤ) (i j : Fin m) :=
  R.divide (R.int (gramI M i j)) (4^49)

theorem gram_val {m : ℕ} [NeZero m] (M : Matrix (Fin m) (Fin m) ℤ) (i j : Fin m)
    (x y z : ℝ) : (gramCode M i j).val x y z = Labelled.gram M 49 i j :=
  have he : gramI M i j = ∑ c, M i c * M j c := by
    rw [gramI,Price.Code.isum_eq,← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun c _ => by simp [Fin.ofNat,Nat.mod_eq_of_lt c.isLt]
  by
    rw [gramCode,R.val_div _ _ (by decide : 0 < 4^49),R.val_int,he,Labelled.gram_entry]
    simp only [Int.cast_sum,Int.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

def fCode (r : Trial) (k : Fin 13) (a : Bool) (u : P) (i : Fin 18) :=
  if i.val < r.dim k ∧ (i.val < r.nc k ↔ a = false)
  then cheb u.q (i.val - (if a then r.nc k else 0))
  else R.nat 0

theorem f_val {r : Trial} {a : Bool} {u : P} (k : Fin 13) (i : Fin 18)
    {x y z : ℝ} (h : Valid r a u x y z) :
    (fCode r k a u i).val x y z = r.feature k a (u.t.val x y z) i := by
  simp only [fCode,feature,apply_ite (fun a : R => a.val x y z),R.val_nat,cheb_val,
    Nat.cast_zero,show u.q.val x y z = _ from h]

def active (r : Trial) (k : Fin 13) (a : Bool) (i : Fin 18) : Bool :=
  decide (i.val < r.dim k ∧ (i.val < r.nc k ↔ a = false))

/-- Inactive rows are removed before multiplying large coefficient words.
Either a zero feature or an entire zero column suffices. -/
def rootSum (r : Trial) (k : Fin 13) (a b : Bool) (u v : P) :=
  total 18 fun j =>
    if active r k b j then
      (total 18 fun i =>
        if active r k a i then fCode r k a u i * gramCode (packed (r.rawRoot k) 18) i j
        else R.nat 0) * fCode r k b v j
    else R.nat 0

theorem zeroFeature {r : Trial} {k : Fin 13} {a : Bool} {i : Fin 18}
    (h : ¬active r k a i = true) (x : ℝ) : r.feature k a x i = 0 := by
  simp only [active,decide_eq_true_eq] at h
  rw [feature,if_neg h]

theorem rootSum_val {r : Trial} {k : Fin 13} {a b : Bool} {u v : P} {x y z : ℝ}
    (hu : Valid r a u x y z) (hv : Valid r b v x y z) :
    (rootSum r k a b u v).val x y z =
      ∑ j, ∑ i, r.feature k a (u.t.val x y z) i * r.root k i j * r.feature k b (v.t.val x y z) j :=
  by
    rw [rootSum,total_val]
    exact sum_congr rfl fun j _ =>
      if hj : active r k b j = true then by
        rw [if_pos hj,R.val_mul,total_val,f_val _ _ hv,sum_mul]
        exact sum_congr rfl fun i _ =>
          if hi : active r k a i = true then by
            rw [if_pos hi,R.val_mul,f_val _ _ hu,gram_val]; rfl
          else by simp only [if_neg hi,zeroFeature hi,R.val_nat,Nat.cast_zero,zero_mul]
      else by simp only [if_neg hj,zeroFeature hj,mul_zero,sum_const_zero,R.val_nat,Nat.cast_zero]

def formCode (r : Trial) (a b : Bool) (u v : P) (w : R) :=
  total 13 fun k => rootSum r k a b u v * circle u.t v.t w k.val

theorem form_val {r : Trial} {a b : Bool} {u v : P} (w : R) {x y z : ℝ}
    (hu : Valid r a u x y z) (hv : Valid r b v x y z) :
    (formCode r a b u v w).val x y z =
      r.form a b (u.t.val x y z) (v.t.val x y z) (w.val x y z) := by
  simp only [formCode,form,total_val,R.val_mul,rootSum_val hu hv,circle_val]

def taxCode (m : ℕ) (u : R) :=
  total 13 fun j => (total 13 fun i =>
    cheb u i.val * gramCode (packed m 13) i j) * cheb u j.val

theorem tax_val (a : Bool) (m : ℕ) (u : R) (x y z : ℝ) :
    (taxCode m u).val x y z = taxes a m (u.val x y z) := by
  simp only [taxCode,taxes,total_val,R.val_mul,gram_val,cheb_val,sum_mul]

def value (w : List ℤ) (u : R) := R.divide (Price.Code.table w u) 2
def coefficient (n : ℤ) := R.divide (R.int n) (2^49)
def maximum (w : List ℤ) := R.divide (absTable w) 2

theorem value_val (w : List ℤ) (u : R) (x y z : ℝ) :
    (value w u).val x y z = norm w (u.val x y z) := by
  rw [value,R.val_div _ _ (by decide : 0 < 2),table_val,Nat.cast_ofNat,norm]

theorem coefficient_val (n : ℤ) (x y z : ℝ) :
    (coefficient n).val x y z = (n:ℝ)/2^49 := by
  rw [coefficient,R.val_div _ _ (by decide : 0 < 2^49),R.val_int,Nat.cast_pow,Nat.cast_ofNat]

theorem maximum_val (w : List ℤ) (x y z : ℝ) :
    (maximum w).val x y z = mass w := by
  rw [maximum,R.val_div _ _ (by decide : 0 < 2),absTable_val,Nat.cast_ofNat,mass]

variable {r : Trial} {a b c : Bool} {u v w : P} {x y z : ℝ}

def bit (a : Bool) := R.nat (if a then 1 else 0)

theorem bit_val (a : Bool) (x y z : ℝ) : (bit a).val x y z = e a := by cases a <;> simp [bit,e]

def unitCode (r : Row) (a b c : Bool) :=
  R.divide (R.divide (R.int r.a * bit a) 16 +
    R.divide (R.int r.b * bit a * (bit b * bit c)) 3 +
    R.int r.c * (bit b * bit c) + R.divide (R.int r.d) 2448) (2^49)

theorem unit_val (r : Row) (a b c : Bool) (x y z : ℝ) :
    (unitCode r a b c).val x y z = unit r a b c := by
  simp only [unitCode, unit, R.val_div _ _ (by decide : 0 < 2^49),
    R.val_div _ _ (by decide : 0 < 16), R.val_div _ _ (by decide : 0 < 3),
    R.val_div _ _ (by decide : 0 < 2448),R.val_add,R.val_mul,R.val_int,bit_val,
    Nat.cast_ofNat,Nat.cast_pow]

def combine (a b c : Bool) (x y z : R) :=
  (bit b + bit c + R.divide (R.nat 2*(bit a-R.nat 4)) 16) * x +
  (R.divide (R.nat 2*(R.nat 5-bit a)) 16-bit b-bit c) * y +
  (R.divide (R.nat 2) 16-bit b*bit c) * z

theorem combine_val (a b c : Bool) (x y z : ℝ) (X Y Z : R) :
    (combine a b c X Y Z).val x y z = tax a b c (X.val x y z) (Y.val x y z) (Z.val x y z) := by
  simp only [combine, tax, R.val_add,R.val_sub,R.val_mul,R.val_nat,
    R.val_div _ _ (by decide : 0 < 16),bit_val,Nat.cast_ofNat]

def shareCode (r : Trial) (a b c : Bool) (u : P) :=
  R.divide (value (r.h a) u.q - coefficient (r.ep a) -
    R.nat 2 * formCode r a a u u (R.nat 1) - R.nat 2*zCode u.t r.row.zonal 1) 16 +
    unitCode r.row a b c -
    if r = .widemd then combine a b c (taxCode (r.taxmin a) u.q)
      (taxCode (r.taxmax a) u.q) (if a then taxCode (r.taxcommon a) u.q else R.nat 0)
    else R.nat 0

theorem share_val (b c : Bool) (hu : Valid r a u x y z) :
    (shareCode r a b c u).val x y z = r.share a b c (u.t.val x y z) := by
  simp only [shareCode,share,edgeAmount,term,R.val_div _ _ (by decide : 0 < 16),
    R.val_add,R.val_sub,R.val_mul,R.val_nat,apply_ite (fun k : R => k.val x y z),
    form_val _ hu hu,z_val,unit_val,combine_val,tax_val a,value_val,coefficient_val,
    Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,Int.cast_natCast,
    show u.q.val x y z = _ from hu]

def lossCode (r : Trial) (a b : Bool) (u v : P) (w : R) :=
  (w-u.t*v.t)*value (r.st a) u.q * value (r.q b) v.q -
    maximum (r.st a) * coefficient (r.er b)

theorem loss_val (w : R) (hu : Valid r a u x y z) (hv : Valid r b v x y z) :
    (lossCode r a b u v w).val x y z =
      r.loss a b (u.t.val x y z) (v.t.val x y z) (w.val x y z) := by
  simp only [lossCode,loss,fn,deriv,radius,R.val_mul,R.val_sub,value_val,coefficient_val,maximum_val,
    Int.cast_natCast,show u.q.val x y z = _ from hu,show v.q.val x y z = _ from hv]

def Kcode (r : Trial) (a b : Bool) (u v : P) (w : R) :=
  formCode r a b u v w - R.divide (lossCode r a b u v w + lossCode r b a v u w) 2

theorem K_val (w : R) (hu : Valid r a u x y z) (hv : Valid r b v x y z) :
    (Kcode r a b u v w).val x y z = r.K a b (u.t.val x y z) (v.t.val x y z) (w.val x y z) := by
  simp only [Kcode,K,R.val_sub,R.val_add,R.val_div _ _ (by decide : 0 < 2),
    form_val _ hu hv,loss_val _ hu hv,loss_val _ hv hu,Nat.cast_ofNat]

def triple (r : Trial) (a b c : Bool) (u v w : P) :=
  shareCode r a b c u + shareCode r b a c v + shareCode r c a b w -
    R.nat 2*(Kcode r a b u v w.t + Kcode r a c u w v.t + Kcode r b c v w u.t) -
      (coefficient r.row.constant - R.divide (R.int r.row.allowance) (10^9))

theorem triple_val (hu : Valid r a u x y z) (hv : Valid r b v x y z) (hw : Valid r c w x y z) :
    (triple r a b c u v w).val x y z =
      r.estimate a b c (u.t.val x y z) (v.t.val x y z) (w.t.val x y z) - r.base := by
  simp only [triple,estimate,base,R.val_sub,R.val_add,R.val_mul,R.val_nat,
    R.val_div _ _ (by decide : 0 < 10^9), R.val_int,
    share_val _ _ hu,share_val _ _ hv,share_val _ _ hw,
    K_val _ hu hv,K_val _ hu hw,K_val _ hv hw,coefficient_val,Nat.cast_ofNat,Nat.cast_pow]

def program (r : Trial) (a b c : Bool) :=
  triple r a b c (point r a (R.onevar 0)) (point r b (R.onevar 1)) (point r c (R.onevar 2))

theorem program_val (r : Trial) (a b c : Bool) (x y z : ℝ) :
    (program r a b c).val x y z =
      r.estimate a b c (Bern.arg (span r a) x) (Bern.arg (span r b) y)
        (Bern.arg (span r c) z) - r.base :=
  have he := triple_val (point_valid r a (R.onevar 0) x y z)
    (point_valid r b (R.onevar 1) x y z) (point_valid r c (R.onevar 2) x y z)
  by rw [point_val,point_val,point_val,R.val_var,R.val_var,R.val_var] at he; exact he

theorem certified {P : CAP.Bernstein.Params} {A D s : ℕ}
    (hd : 0 < s) (h : (program r a b c).agreesR P A s = true)
    (hc : Bern.ConeOK P D s (span r a) (span r b) (span r c))
    (hs : Bern.Sign P A D) : r.test a b c :=
  fun x hx y hy z hz he =>
    let ⟨hc',wx,wy,wz,ha⟩ := hc
    let ⟨hx',ex⟩ := Bern.Span.param wx (span_in hx)
    let ⟨hy',ey⟩ := Bern.Span.param wy (span_in hy)
    let ⟨hz',ez⟩ := Bern.Span.param wz (span_in hz)
    have hdet := Bern.negDet_le hc' ha
      (x := (span r a).coord x) (y := (span r b).coord y)
      (z := (span r c).coord z) (by rw [ex,ey,ez]; exact he)
    have h₀ := div_nonneg (hs _ _ _ hx' hy' hz' hdet) (Nat.cast_nonneg (α := ℝ) s)
    have h₁ := h₀.trans_eq (R.agreesR_sound hd h _ _ _).symm
    sub_nonneg.mp (by simpa only [program_val,ex,ey,ez] using h₁)

end Thomson18.DrawingCounts.Triple.Trial.Code

