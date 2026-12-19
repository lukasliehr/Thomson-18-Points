import T18.GraphBoundsMarkedFast

/-! Move the highest Kronecker variable to the outer matrix factor.
The original checks are recovered by evaluating each equal polynomial
at the same real substitution and cancelling the common denominator. -/
noncomputable section
namespace Thomson18.Marked.Special.Swap
open Box12 Box12.Code CAP CAP.Bernstein Crossing Crossing.Separation.Poly Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def on (D : Endpoint) (u v w : R) :=
  R.sum (fun k => form D k v u * circle u v w k) 13

def outer (D : Endpoint) :=
  let x := R.onevar 0
  let y := R.onevar 1
  let z := R.onevar 2
  (-(R.nat 2 * (on D x y z + on D x z y + on D y z x)) - fixed D)

theorem on_eq (i : Fin 19) (u v w : R) (x y z : ℝ) :
    (on (endpoint i) u v w).val x y z = (Code.root (endpoint i) u v w).val x y z := by
  simp only [on,Code.root,total_val,R.val_mul,form_val]
  exact sum_congr rfl fun k _ => congrArg (· * _) (bil_symm i k _ _)

theorem outer_eq (i : Fin 19) (x y z : ℝ) :
    (outer (endpoint i)).val x y z = (mixed (endpoint i)).val x y z := by
  simp only [outer,mixed,R.val_sub,R.val_neg,R.val_mul,R.val_add,on_eq]

def fastLeft (D : Endpoint) (p : Panel) :=
  let x := R.onevar 0
  let y := R.onevar 1
  let z := R.onevar 2
  outer D + Cache.correction D p.patch p.patch p.patch +
    R.divide (R.nat 816 * dyad D.tau) 16 +
    dyad D.opening * (approx p y*(z-x*y)+approx p z*(y-x*z)+
      approx p x*R.divide (R.nat 1-x^2) 8) -
    R.divide (p.patch.eps+p.patch.eps+p.patch.eps) 16 +
    dyad D.charge * (R.nat 1-R.divide (R.nat D.common) 16) -
    R.nat 2*extRe D x y z - R.nat 2*extRe D x z y - p.cost.poly x

def top (i j : Fin 19) (p q : Panel) :=
  combine i j (fastLeft (endpoint i) p) (fastLeft (endpoint j) q)

def lo (i j : Fin 19) (p q : Panel) :=
  let δ := determinant (R.onevar 0) (R.onevar 1) (R.onevar 2)
  (R.nat 62500*δ^2+R.nat 80725*δ+R.nat 2601)*top i j p q +
    (R.nat 117500*δ^2+R.nat 23970*δ)*side i j p q

def hi (i j : Fin 19) (p q : Panel) :=
  let δ := determinant (R.onevar 0) (R.onevar 1) (R.onevar 2)
  R.nat 520*top i j p q + (R.nat 400*δ+R.nat 169)*side i j p q

theorem fastLeft_eq (i : Fin 19) (p : Panel) (x y z : ℝ) :
    (fastLeft (endpoint i) p).val x y z = (lhs (endpoint i) p).val x y z := by
  simp only [fastLeft,lhs,full,R.val_add,R.val_sub,outer_eq]

theorem top_eq (i j : Fin 19) (p q : Panel) (x y z : ℝ) :
    (top i j p q).val x y z = (main i j p q).val x y z := by
  simp only [top,main,combine_val,fastLeft_eq]

theorem lo_eq (i j : Fin 19) (p q : Panel) (x y z : ℝ) :
    (lo i j p q).val x y z = (smallRoot i j p q).val x y z := by
  simp only [lo,smallRoot,R.val_add,R.val_mul,top_eq]

theorem hi_eq (i j : Fin 19) (p q : Panel) (x y z : ℝ) :
    (hi i j p q).val x y z = (largeRoot i j p q).val x y z := by
  simp only [hi,largeRoot,R.val_add,R.val_mul,top_eq]

theorem cast_ev (g : Fin 3 → ℕ) (a : Expr) :
    (Fast.ev g a : ℝ) = a.value (g 0) (g 1) (g 2) := by
  have hg : (Nat.castRingHom ℝ) ∘ g = ![(g 0:ℝ),g 1,g 2] := by
    funext i
    fin_cases i <;> rfl
  rw [Fast.ev_eq,Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Expr.value,← hg,
    Expr.map_unsigned]
  rfl

theorem val_eq {a b : R} (he : ∀ x y z, b.val x y z = a.val x y z)
    (hd : a.den = b.den) (P : Params) : Fast.val P b = Fast.val P a := by
  let g := kpt P.V (Nat.succ P.n)
  have h := he (g 0) (g 1) (g 2)
  rw [R.val,R.val,hd] at h
  have hpos : (b.den:ℝ) ≠ 0 := by exact_mod_cast b.pos.ne'
  unfold Fast.val
  apply congrArg (fun t : ℤ => (bias P:ℤ)+t)
  apply Int.cast_injective (α := ℝ)
  rw [cast_ev,cast_ev]
  exact (div_left_inj' hpos).mp h

def fit (P : Params) (a b : R) :=
  let t := Expr.lit 1 * a.num
  Nat.beq a.den b.den && Nat.ble 1 P.V && degOK (Nat.succ P.n) t &&
    bitsOK P 1 t && decide (0 ≤ Fast.val P b) && dataOk P (Fast.packed P b)

theorem fit_eq {P : Params} {a b : R} (he : ∀ x y z, b.val x y z = a.val x y z)
    (hf : fit P a b = true) : Fast.fit P a = true ∧ Fast.packed P b = Fast.packed P a := by
  simp only [fit,Bool.and_eq_true,Nat.beq_eq] at hf
  have hv := val_eq he hf.1.1.1.1.1 P
  simp only [Fast.packed,hv] at hf
  exact ⟨by simp only [Fast.fit,Fast.packed,Bool.and_eq_true]
            exact ⟨⟨⟨⟨hf.1.1.1.1.2,hf.1.1.1.2⟩,hf.1.1.2⟩,hf.1.2⟩,hf.2⟩,
         congrArg Int.toNat hv⟩

def test (i j : Fin 19) (n : ℕ) (a b : R) (g : CAP.Bernstein.Tree) :=
  let P := paramsC i j n
  fit P a b && CAP.Bernstein.check P (Fast.packed P b) g

theorem test_sound {i j : Fin 19} {n : ℕ} {a b : R} {g : CAP.Bernstein.Tree}
    (he : ∀ x y z, b.val x y z = a.val x y z) (h : test i j n a b g = true) :
    checked i j n a g = true := by
  obtain ⟨hf,hg⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hh,hv⟩ := fit_eq he hf
  apply Fast.test_sound
  simp only [Fast.test,Bool.and_eq_true]
  exact ⟨hh,hv ▸ hg⟩

#print axioms test_sound
end Thomson18.Marked.Special.Swap
