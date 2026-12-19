import T18.LabelledTriple

/-! From one packed identity to an actual expanded square witness. -/
noncomputable section
namespace Thomson18.Labelled.K
open CAP.Wsos MvPolynomial

variable {P : Params}

def Rem.tail (P : Params) (r : Rem) := tailOf P r.S r.cp r.cn r.p r.n

theorem Rem.pos {r : Rem} {a : E P} (h : r.valid a = true) : 0 < r.S :=
  have h' := h
  by simp only [valid, check, Bool.and_eq_true, Nat.blt_eq] at h'; exact h'.1.1.1.1

theorem Rem.sound {r : Rem} {a : E P} (gp : Good P) (h : r.valid a = true) :
    a.poly = (r.tail P).poly :=
  have he := check_poly gp (show check r.S (a - divide (dif r.cp r.cn) r.S) r.p r.n = true from h)
  by
    rw [poly_sub, poly_divide _ _ (pos h), poly_dif, ← C_mul] at he
    rw [tail, tailOf_poly, ← he, div_eq_inv_mul]
    ring

theorem Rem.round {r : Rem} {a : E P} (h : r.valid a = true) {fl : ℕ}
    (hc : r.credit P fl = true) : (fl:ℝ) - 2^127 ≤ 10^30 * (r.tail P).floor :=
  have hp : (0:ℝ) < r.S := Nat.cast_pos.mpr (pos h)
  have h₀ : (fl:ℝ)*r.S + 10^30*(r.cn + (chebSum P r.p : ℝ) + chebSum P r.n) ≤
      10^30*(r.cp : ℝ) + 2^127*r.S := by exact_mod_cast Nat.ble_eq.mp hc
  by
    rw [tail, tailOf_floor, ← mul_div_assoc, le_div_iff₀ hp]
    linarith only [h₀]

def witness (hP : Fit P) (e : ℕ) (t : Bundle) (r : Rem) : Witness :=
  let col := colR hP e (P.d-1) (Nat.sub_le _ _)
  let w := witAdd (witBase (r.tail P)) .one (colR hP e P.d le_rfl t.one)
  let w := witAdd w (.lo 0) (col t.xlo)
  let w := witAdd w (.hi 0) (col t.xhi)
  let w := witAdd w (.lo 1) (col t.ylo)
  let w := witAdd w (.hi 1) (col t.yhi)
  let w := witAdd w (.lo 2) (col t.zlo)
  let w := witAdd w (.hi 2) (col t.zhi)
  witAdd w .det (colR hP e (P.d-2) (Nat.sub_le _ _) t.det)

theorem discr_poly (u v w : E P) :
    (discr u v w).poly = determinant u.poly v.poly w.poly := by
  simp only [discr,determinant,pow_two,poly_add,poly_sub,poly_mul,poly_nat,Nat.cast_one,Nat.cast_ofNat,map_ofNat,map_one]

theorem witness_expand (hP : Fit P) (e : ℕ) (t : Bundle) (r : Rem) (u v w : E P) :
    (witness hP e t r).expand (determinant u.poly v.poly w.poly) =
      (r.tail P).poly + (bonus hP e t u v w).poly := by
  simp only [witness, witAdd_expand, witBase_expand, Weight.poly, bonus, poly_add, poly_mul,
    poly_sub, poly_squares, poly_nat, Nat.cast_one, map_one, one_mul, poly_X0, poly_X1, poly_X2,
    discr_poly, add_assoc]

def detP (P : Params) (k : Key) :=
  determinant (affine k.x (X0 : E P)).poly (affine k.y (X1 : E P)).poly (affine k.z (X2 : E P)).poly

theorem sound {hP : Fit P} {d : Shape} {k : Key} {fl : ℕ} {t : Bundle} {r : Rem}
    (h : test hP d k fl t r = true) :
    (lhs P d k).poly = (witness hP d.ea t r).expand (detP P k) ∧
    (fl:ℝ) - 2^127 ≤ 10^30 * (witness hP d.ea t r).tail.floor :=
  have hh := Bool.and_eq_true_iff.mp h
  have he := Rem.sound hP.good hh.2
  ⟨by rw [poly_sub] at he; rw [detP, witness_expand]; exact sub_eq_iff_eq_add.mp he,
   Rem.round hh.2 hh.1⟩

end Thomson18.Labelled.K
