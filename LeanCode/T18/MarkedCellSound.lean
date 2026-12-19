import T18.GlobalFactors
import T18.MarkedCellBall
import T18.MarkedC03
import CAP.Interval.Ball

/-! # Direct enclosure of the §3.2 coefficients with CAP.Interval -/
namespace Thomson18.Marked.Cell
open CAP CAP.Interval
noncomputable section
abbrev E := FEnc 100 bias
variable {x y : I} {u v : ℝ}

theorem ek (n : ℕ) : E (k n) n :=
  FEnc.of_enc (by simpa [Nat.shiftLeft_eq] using nat_sound 100 bias n)

theorem e0 : E (k 0) 0 := by simpa using ek 0
theorem e1 : E (k 1) 1 := by simpa using ek 1
theorem e2 : E (k 2) 2 := by simpa using ek 2
theorem e3 : E (k 3) 3 := by simpa using ek 3
theorem e4 : E (k 4) 4 := by simpa using ek 4
theorem e16 : E (k 16) 16 := by simpa using ek 16
theorem e18 : E (k 18) 18 := by simpa using ek 18
theorem e32 : E (k 32) 32 := by simpa using ek 32
theorem e100 : E (k 100) 100 := by simpa using ek 100
theorem e218 : E (k 218) 218 := by simpa using ek 218
theorem e250 : E (k 250) 250 := by simpa using ek 250
theorem e816 : E (k 816) 816 := by simpa using ek 816
theorem e1000000000000000 : E (k 1000000000000000) 1000000000000000 := by simpa using ek 1000000000000000

theorem eA (h : E x u) (g : E y v) : E (a x y) (u+v) := fadd_sound h g
theorem eS (h : E x u) (g : E y v) : E (s x y) (u-v) := fsub_sound h g
theorem eM (h : E x u) (g : E y v) : E (m x y) (u*v) := fmul_sound h g
theorem eD (h : E x u) (g : E y v) : E (d x y) (u/v) :=
  (div_eq_mul_inv u v).symm ▸ eM h (finv_sound g)
theorem eSq (h : E x u) : E (sq x) (u^2) := (_root_.sq u).symm ▸ eM h h
theorem eCb (h : E x u) : E (cb x) (u^3) := (pow_succ u 2).symm ▸ eM (eSq h) h
theorem ePow (h : E x u) : ∀ n, E (pw x n) (u^n)
  | 0 => by simpa [pw] using e1
  | n+1 => (pow_succ u n).symm ▸ eM (ePow h n) h

theorem eInt (i : ℤ) : E (int i) i :=
  have hi : (i.toNat:ℝ) - ((-i).toNat:ℝ) = i := by
    exact_mod_cast (show (i.toNat:ℤ) - ((-i).toNat:ℤ) = i by omega)
  by simpa only [hi,int] using eS (ek i.toNat) (ek (-i).toNat)

theorem e52 : E (k 4503599627370496) (2^52) := by norm_num; simpa using ek 4503599627370496
theorem eScale (i : ℕ) : E (scale52 i) ((i:ℝ)/2^52) := eD (ek i) e52
theorem eSplit (i : ℤ) : E (split52 i) ((i:ℝ)/2^52) := eD (eInt i) e52

theorem eBmul (h : E x u) (g : E y v) : E (bmul x y) (u*v) := by
  unfold bmul
  split
  · rename_i H
    obtain ⟨hp,hf⟩ := Bool.and_eq_true_iff.mp H
    obtain ⟨hm,hr⟩ := Bool.and_eq_true_iff.mp hp
    have he := h hf
    rw [Enc, Nat.eq_of_beq_eq_true hm, Nat.eq_of_beq_eq_true hr,
      Nat.cast_zero, sub_self, sub_zero, abs_nonpos_iff] at he
    have hu := (mul_eq_zero.mp he).resolve_right (by positivity)
    simpa [hu] using e0
  · exact eM h g

theorem eSumNat (f : ℕ → I) (g : ℕ → ℝ) (n : ℕ)
    (h : ∀ i, i < n → E (f i) (g i)) : E (sum n f) (∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => simpa [sum] using e0
  | succ n ih =>
    exact (Finset.sum_range_succ g n).symm ▸ eA
      (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

theorem eSum {n : ℕ} (f : ℕ → I) (g : Fin n → ℝ)
    (h : ∀ i : Fin n, E (f i) (g i)) : E (sum n f) (∑ i, g i) :=
  let t (i : ℕ) := if hi : i < n then g ⟨i,hi⟩ else 0
  have ht : ∀ i, i < n → E (f i) (t i) :=
    fun i hi => by simpa only [t, dif_pos hi] using h ⟨i,hi⟩
  have he : (∑ i, g i) = ∑ i ∈ Finset.range n, t i :=
    (Finset.sum_congr rfl fun i _ => show g i = t i from by simp [t, i.isLt]).trans
      (Fin.sum_univ_eq_sum_range t n)
  he.symm ▸ eSumNat f t n ht

def In (n e : ℕ) (u : ℝ) : Prop := |u*2^100 - (n:ℝ)*2^80| ≤ 2^e

theorem natShift (n e : ℕ) : Nat.shiftLeft n e = n * 2^e := Nat.shiftLeft_eq n e

theorem eRadius {n e : ℕ} (h : In n e u) : E (radius n e) u :=
  FEnc.of_enc (by simpa only [Enc, Nat.add_eq, Nat.cast_add, add_sub_cancel_left,
    natShift, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
    one_mul, In] using h)

theorem pass (h : E x u) (c : ok x = true) : 0 ≤ u :=
  let ⟨hf,hle⟩ := Bool.and_eq_true_iff.mp c
  have hn : bias + x.2.1 ≤ x.1 := Nat.le_of_ble_eq_true hle
  have hr : (bias:ℝ) + x.2.1 ≤ x.1 := by exact_mod_cast hn
  have hh := (abs_le.mp (h hf)).1
  nonneg_of_mul_nonneg_left (show 0 ≤ u*2^100 by linarith only [hh,hr]) (by positivity)


theorem off_eq (n : ℕ) : ∀ i, off n i = CAP.triOff n i
  | 0 => (CAP.triOff_zero _).symm
  | i+1 => (congrArg (· + (n-i)) (off_eq n i)).trans (CAP.triOff_succ _ _).symm

theorem digit_eq (D : Endpoint) (b i j : ℕ) :
    digit D b i j = CAP.triEnt 160 (params b).n (raw D b).1 i (j-i) :=
  congrArg (fun o => slot 160 (raw D b).1 (o + (j-i))) (off_eq _ _)

theorem shifted_value (a c v : ℕ) (h : c*2^47 ≤ a) :
    (((Nat.add (Nat.sub a (Nat.shiftLeft c 47)) (Nat.shiftLeft v 47) : ℕ):ℝ) - (a:ℝ)) =
       ((v:ℝ) - c)*2^47 := by
  simp only [natShift, Nat.add_eq, Nat.sub_eq, Nat.cast_add, Nat.cast_sub h,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

theorem shifted_ball (a c v : ℕ) (h : c*2^47 ≤ a) :
    FEnc 100 a (Nat.add (Nat.sub a (Nat.shiftLeft c 47)) (Nat.shiftLeft v 47),0,true)
      (((v:ℝ) - c)/2^53) :=
  FEnc.of_enc (by
    rw [Enc, shifted_value a c v h, Nat.cast_zero, abs_nonpos_iff]
    ring)

theorem eLower (D : Endpoint) (b i j : ℕ) :
    E (lower D b i j) ((CAP.PSD.dataEntry (params b) (raw D b).1 i j:ℝ) / 2^53) :=
  have he : CAP.PSD.dataEntry (params b) (raw D b).1 i j = (digit D b i j:ℤ) - 2^50 :=
    (congrArg (fun v : ℕ => (v:ℤ)-2^50) (digit_eq D b i j)).symm
  have hu : (CAP.PSD.dataEntry (params b) (raw D b).1 i j:ℝ) / 2^53 =
      ((digit D b i j:ℝ) - ((1125899906842624:ℕ):ℝ))/2^53 := by
    rw [he, Int.cast_sub, Int.cast_pow, Int.cast_natCast]
    norm_num
  by
    rw [hu]
    exact shifted_ball bias 1125899906842624 (digit D b i j) (by decide +kernel)

variable (r : Fin 19) (b : Fin 13)
theorem eEntry (i j : Ix b) :
    E (entry (endpoint r) b i j) (block r b i j) :=
  let D := endpoint r
  have hE : block r b i j =
      (CAP.PSD.gram (params b) (raw D b).1 i j:ℝ) / 2^53 := by
    simp [D, block, Matrix.smul_apply,div_eq_mul_inv,mul_comm]
  have hG : CAP.PSD.gram (params b) (raw D b).1 i j =
      (if i = j then 2 * CAP.PSD.dataEntry (params b) (raw D b).1 i i
       else if i < j then CAP.PSD.dataEntry (params b) (raw D b).1 i j
       else CAP.PSD.dataEntry (params b) (raw D b).1 j i) := rfl
  by
    rw [hE,hG]
    simp only [entry, Nat.beq_eq, Nat.blt_eq, ← Fin.ext_iff, ← Fin.lt_def]
    split_ifs with eq lt
    · simpa only [Int.cast_mul, Int.cast_ofNat,two_mul, Int.cast_add,add_div] using
        eA (eLower D b i i) (eLower D b i i)
    · exact eLower D b i j
    · exact eLower D b j i

theorem eForm {f g : ℕ → I} {u v : Ix b → ℝ}
    (hf : ∀ i : Ix b, E (f i) (u i)) (hg : ∀ j : Ix b, E (g j) (v j)) :
    E (form (endpoint r) b f g) (bil r b u v) :=
  eSum _ _ fun i : Ix b =>
    have hsum : E (sum (params b).n (fun j => m (entry (endpoint r) b i j) (g j)))
        (∑ j, block r b i j * v j) := eSum _ _ fun j => eM (eEntry r b i j) (hg j)
    by simpa only [Finset.mul_sum] using eBmul (hf i) hsum

variable {x y z : I} {u v w : ℝ}
theorem eCh (h : E x u) : ∀ n, E (ch x n) (CAP.Wsos.tV u n)
  | 0 => e1
  | 1 => h
  | n+2 => eS (eM (eM e2 h) (eCh h (n+1))) (eCh h n)

theorem eLeg (h : E x u) : ∀ n, E (leg x n) (Zonal.P n u)
  | 0 => by simpa only [Zonal.P_zero,leg] using e1
  | 1 => by simpa only [Zonal.P_first,leg] using h
  | n+2 =>
    have he : Zonal.P (n+2) u =
      (((2:ℝ)*n+3)*u*Zonal.P (n+1) u - ((n:ℝ)+1)*Zonal.P n u) / ((n:ℝ)+2) :=
      (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans (Zonal.legendre_rec n u))
    he.symm ▸ eD (eS (eM (eM (eA (eM e2 (ek n)) e3) h) (eLeg h (n+1)))
      (eM (eA (ek n) e1) (eLeg h n))) (eA (ek n) e2)

theorem eQ (h : E x u) (g : E y v) (l : E z w) :
    ∀ n, E (q x y z n) (Zonal.Q n u v w)
  | 0 => e1
  | 1 => eS l (eM h g)
  | n+2 => eS (eM (eM e2 (eS l (eM h g))) (eQ h g l (n+1)))
      (eM (eM (eS e1 (eSq h)) (eS e1 (eSq g))) (eQ h g l n))

theorem eArg (h : E x u) : E (arg x) (argument u) :=
  eD (eA (eM e250 h) e32) e218

theorem eBasis (h : E x u) (i : Ix b) : E (basisB b x i) (basis b u i) := by
  simp only [basisB, basis,Nat.blt_eq,Nat.sub_eq]
  split
  · exact eCh (eArg h) i
  · exact e0

theorem eKern (h : E x u) (g : E y v) (l : E z w) :
    E (kernel (endpoint r) x y z b) (kernels r b u v w) :=
  eM (eForm r b (eBasis b h) (eBasis b g)) (eQ h g l b)

theorem eTerms (h : E x u) : E (force (endpoint r) x) (F r u) :=
  eSum _ _ fun j : Fin 12 => eM (eSplit _) (eCh (eArg h) j)

theorem eLegs (h : E x u) : E (legs (endpoint r) x) (legVal r u) :=
  eSum _ _ fun j : Fin 12 => eM (eScale _) (eLeg h (j.val+1))

theorem eDot (h : E x u) : E (dotB x) (Poly.dot u) := eS e1 (eD (eSq h) e2)

theorem eRoots {S f g : I} {S' f' g' : ℝ}
    (hS : E S S') (h : E x u) (h' : E y v) (h'' : E z w)
    (hf : E f f') (hg : E g g') :
    E (roots (endpoint r) S x y z f g) (Poly.rooted r S' u v w f' g') :=
  eA (eM hS (eSum _ _ fun b : Fin 13 => eKern r b h h' h''))
    (eD (eA (eM (eTerms r h) (eM hg (eS h'' (eM h h'))))
              (eM (eTerms r h') (eM hf (eS h'' (eM h' h))))) e2)

theorem eRadial {S f : I} {S' f' : ℝ}
    (hS : E S S') (h : E x u) (h' : E y v) (hf : E f f') :
    E (radialB (endpoint r) S x y f) (Poly.radial r S' u v f') :=
  eD (eS (eS (eM (eSq h) hf) (eM (eM e2 hS) (eLegs r h')))
    (eM e2 (eRoots r hS h' h' e1 hf hf))) e16

theorem ePlain (h : E x u) (g : E y v) (l : E z w) :
    E (plain (endpoint r) x y z) (Poly.ordinary r u v w) :=
  let S := eCb (eM (eM h g) l)
  let t := eDot h
  let p := eDot g
  let q := eDot l
  let h₁ := eCb (eM g l)
  let h₂ := eCb (eM h l)
  let h₃ := eCb (eM h g)
  eS (eS (eA (eA (eRadial r S h t h₁) (eRadial r S g p h₂)) (eRadial r S l q h₃))
      (eM e2 (eA (eA (eRoots r S t p q h₁ h₂) (eRoots r S t q p h₁ h₃))
        (eRoots r S p q t h₂ h₃))))
    (eM S (eA (eA (eScale (endpoint r).bound) (eSplit (endpoint r).tau))
      (eD (eM e18 (eLegs r e1)) e816)))

theorem plain_positive {i j l e : ℕ} (h : In i e u) (g : In j e v) (f : In l e w)
    (hc : ok (plain (endpoint r) (radius i e) (radius j e) (radius l e)) = true) :
    0 ≤ 2^52 * Poly.ordinary r u v w :=
  mul_nonneg (by positivity) (pass (ePlain r (eRadius h) (eRadius g) (eRadius f)) hc)

#print axioms plain_positive
end
end Thomson18.Marked.Cell

