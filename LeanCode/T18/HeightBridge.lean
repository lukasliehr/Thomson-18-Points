import T18.HeightData
import T18.HeightOrbit

/-! Match every program input to its pair type, then use the checked census. -/
noncomputable section
namespace Thomson18.Height
open Orbit Cert
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

private theorem cost0 (p : Pt) : cost p (0, 1, 0) = s29.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((↑(1:ℕ):ℝ) * ((↑(0:ℕ):ℝ) - (↑(1:ℕ):ℝ)))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost1 (p : Pt) : cost p (0, 2, 0) = s36.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((↑(1:ℕ):ℝ) * p.1)))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost2 (p : Pt) : cost p (0, 3, 0) = s43.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((↑(1:ℕ):ℝ) * p.2)))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost3 (p : Pt) : cost p (0, 4, 0) = s50.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((↑(1:ℕ):ℝ) * ((↑(0:ℕ):ℝ) - p.2))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost4 (p : Pt) : cost p (0, 5, 0) = s57.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((↑(1:ℕ):ℝ) * ((↑(0:ℕ):ℝ) - p.1))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost5 (p : Pt) : cost p (1, 2, 0) = s64.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * (((↑(0:ℕ):ℝ) - (↑(1:ℕ):ℝ)) * p.1)))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost6 (p : Pt) : cost p (1, 3, 0) = s71.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * (((↑(0:ℕ):ℝ) - (↑(1:ℕ):ℝ)) * p.2)))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost7 (p : Pt) : cost p (1, 4, 0) = s78.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * (((↑(0:ℕ):ℝ) - (↑(1:ℕ):ℝ)) * ((↑(0:ℕ):ℝ) - p.2))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost8 (p : Pt) : cost p (1, 5, 0) = s85.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * (((↑(0:ℕ):ℝ) - (↑(1:ℕ):ℝ)) * ((↑(0:ℕ):ℝ) - p.1))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost9 (p : Pt) : cost p (2, 2, 0) = s92.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * (p.1 * p.1)))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost10 (p : Pt) : cost p (2, 2, -1) = s101.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((p.1 * p.1) - (√(((↑(1:ℕ):ℝ) - (p.1 * p.1))) * √(((↑(1:ℕ):ℝ) - (p.1 * p.1)))))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost11 (p : Pt) : cost p (2, 3, 1) = s110.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((p.1 * p.2) + (√(((↑(1:ℕ):ℝ) - (p.1 * p.1))) * √((((↑(1:ℕ):ℝ) - (p.2 * p.2)) * ((↑(2:ℕ):ℝ))⁻¹))))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost12 (p : Pt) : cost p (2, 3, -1) = s119.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((p.1 * p.2) - (√(((↑(1:ℕ):ℝ) - (p.1 * p.1))) * √((((↑(1:ℕ):ℝ) - (p.2 * p.2)) * ((↑(2:ℕ):ℝ))⁻¹))))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost13 (p : Pt) : cost p (2, 4, 1) = s128.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((p.1 * ((↑(0:ℕ):ℝ) - p.2)) + (√(((↑(1:ℕ):ℝ) - (p.1 * p.1))) * √(((↑(1:ℕ):ℝ) - (p.2 * p.2)))))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost14 (p : Pt) : cost p (2, 4, 0) = s135.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * (p.1 * ((↑(0:ℕ):ℝ) - p.2))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost15 (p : Pt) : cost p (2, 4, -1) = s144.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((p.1 * ((↑(0:ℕ):ℝ) - p.2)) - (√(((↑(1:ℕ):ℝ) - (p.1 * p.1))) * √(((↑(1:ℕ):ℝ) - (p.2 * p.2)))))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost16 (p : Pt) : cost p (2, 5, 1) = s153.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((p.1 * ((↑(0:ℕ):ℝ) - p.1)) + (√(((↑(1:ℕ):ℝ) - (p.1 * p.1))) * √((((↑(1:ℕ):ℝ) - (p.1 * p.1)) * ((↑(2:ℕ):ℝ))⁻¹))))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost17 (p : Pt) : cost p (2, 5, -1) = s162.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((p.1 * ((↑(0:ℕ):ℝ) - p.1)) - (√(((↑(1:ℕ):ℝ) - (p.1 * p.1))) * √((((↑(1:ℕ):ℝ) - (p.1 * p.1)) * ((↑(2:ℕ):ℝ))⁻¹))))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost18 (p : Pt) : cost p (3, 3, 0) = s169.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * (p.2 * p.2)))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost19 (p : Pt) : cost p (3, 3, -2) = s179.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((p.2 * p.2) - ((↑(2:ℕ):ℝ) * (√((((↑(1:ℕ):ℝ) - (p.2 * p.2)) * ((↑(2:ℕ):ℝ))⁻¹)) * √((((↑(1:ℕ):ℝ) - (p.2 * p.2)) * ((↑(2:ℕ):ℝ))⁻¹)))))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost20 (p : Pt) : cost p (3, 4, 1) = s188.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((p.2 * ((↑(0:ℕ):ℝ) - p.2)) + (√((((↑(1:ℕ):ℝ) - (p.2 * p.2)) * ((↑(2:ℕ):ℝ))⁻¹)) * √(((↑(1:ℕ):ℝ) - (p.2 * p.2)))))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost21 (p : Pt) : cost p (3, 4, -1) = s197.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((p.2 * ((↑(0:ℕ):ℝ) - p.2)) - (√((((↑(1:ℕ):ℝ) - (p.2 * p.2)) * ((↑(2:ℕ):ℝ))⁻¹)) * √(((↑(1:ℕ):ℝ) - (p.2 * p.2)))))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost22 (p : Pt) : cost p (3, 5, 2) = s207.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((p.2 * ((↑(0:ℕ):ℝ) - p.1)) + ((↑(2:ℕ):ℝ) * (√((((↑(1:ℕ):ℝ) - (p.2 * p.2)) * ((↑(2:ℕ):ℝ))⁻¹)) * √((((↑(1:ℕ):ℝ) - (p.1 * p.1)) * ((↑(2:ℕ):ℝ))⁻¹)))))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost23 (p : Pt) : cost p (3, 5, 0) = s214.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * (p.2 * ((↑(0:ℕ):ℝ) - p.1))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost24 (p : Pt) : cost p (3, 5, -2) = s224.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((p.2 * ((↑(0:ℕ):ℝ) - p.1)) - ((↑(2:ℕ):ℝ) * (√((((↑(1:ℕ):ℝ) - (p.2 * p.2)) * ((↑(2:ℕ):ℝ))⁻¹)) * √((((↑(1:ℕ):ℝ) - (p.1 * p.1)) * ((↑(2:ℕ):ℝ))⁻¹)))))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost25 (p : Pt) : cost p (4, 4, 0) = s231.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * (((↑(0:ℕ):ℝ) - p.2) * ((↑(0:ℕ):ℝ) - p.2))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost26 (p : Pt) : cost p (4, 4, -1) = s240.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((((↑(0:ℕ):ℝ) - p.2) * ((↑(0:ℕ):ℝ) - p.2)) - (√(((↑(1:ℕ):ℝ) - (p.2 * p.2))) * √(((↑(1:ℕ):ℝ) - (p.2 * p.2)))))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost27 (p : Pt) : cost p (4, 5, 1) = s249.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((((↑(0:ℕ):ℝ) - p.2) * ((↑(0:ℕ):ℝ) - p.1)) + (√(((↑(1:ℕ):ℝ) - (p.2 * p.2))) * √((((↑(1:ℕ):ℝ) - (p.1 * p.1)) * ((↑(2:ℕ):ℝ))⁻¹))))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost28 (p : Pt) : cost p (4, 5, -1) = s258.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((((↑(0:ℕ):ℝ) - p.2) * ((↑(0:ℕ):ℝ) - p.1)) - (√(((↑(1:ℕ):ℝ) - (p.2 * p.2))) * √((((↑(1:ℕ):ℝ) - (p.1 * p.1)) * ((↑(2:ℕ):ℝ))⁻¹))))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost29 (p : Pt) : cost p (5, 5, 0) = s265.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * (((↑(0:ℕ):ℝ) - p.1) * ((↑(0:ℕ):ℝ) - p.1))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl

private theorem cost30 (p : Pt) : cost p (5, 5, -2) = s275.f p :=
  calc
    _ = (√(((↑(2:ℕ):ℝ) - ((↑(2:ℕ):ℝ) * ((((↑(0:ℕ):ℝ) - p.1) * ((↑(0:ℕ):ℝ) - p.1)) - ((↑(2:ℕ):ℝ) * (√((((↑(1:ℕ):ℝ) - (p.1 * p.1)) * ((↑(2:ℕ):ℝ))⁻¹)) * √((((↑(1:ℕ):ℝ) - (p.1 * p.1)) * ((↑(2:ℕ):ℝ))⁻¹)))))))))⁻¹ := by
      norm_num [cost, dot, z, r, div_eq_mul_inv, sq, sub_eq_add_neg]
    _ = _ := by rfl


private theorem coupon {F : Code → ℝ} {l : List Code} {c : Code} {x y : ℝ}
    (n : ℕ) (h : (l.map F).sum = x) (e : F c = y) :
    ((l ++ List.replicate n c).map F).sum = x + ↑n*y := by
  rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, h, e]

private theorem start (F : Code → ℝ) : (([] : List Code).map F).sum = (↑(0:ℕ):ℝ) := by
  simp


private theorem count_sum (F : Code → ℝ) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 : ℝ)
    (e0 : F (0, 1, 0) = a0)
    (e1 : F (0, 2, 0) = a1)
    (e2 : F (0, 3, 0) = a2)
    (e3 : F (0, 4, 0) = a3)
    (e4 : F (0, 5, 0) = a4)
    (e5 : F (1, 2, 0) = a5)
    (e6 : F (1, 3, 0) = a6)
    (e7 : F (1, 4, 0) = a7)
    (e8 : F (1, 5, 0) = a8)
    (e9 : F (2, 2, 0) = a9)
    (e10 : F (2, 2, -1) = a10)
    (e11 : F (2, 3, 1) = a11)
    (e12 : F (2, 3, -1) = a12)
    (e13 : F (2, 4, 1) = a13)
    (e14 : F (2, 4, 0) = a14)
    (e15 : F (2, 4, -1) = a15)
    (e16 : F (2, 5, 1) = a16)
    (e17 : F (2, 5, -1) = a17)
    (e18 : F (3, 3, 0) = a18)
    (e19 : F (3, 3, -2) = a19)
    (e20 : F (3, 4, 1) = a20)
    (e21 : F (3, 4, -1) = a21)
    (e22 : F (3, 5, 2) = a22)
    (e23 : F (3, 5, 0) = a23)
    (e24 : F (3, 5, -2) = a24)
    (e25 : F (4, 4, 0) = a25)
    (e26 : F (4, 4, -1) = a26)
    (e27 : F (4, 5, 1) = a27)
    (e28 : F (4, 5, -1) = a28)
    (e29 : F (5, 5, 0) = a29)
    (e30 : F (5, 5, -2) = a30)
    : (census.map F).sum = (↑(0:ℕ):ℝ) + ↑(1:ℕ) * a0 + ↑(4:ℕ) * a1 + ↑(4:ℕ) * a2 + ↑(4:ℕ) * a3 + ↑(4:ℕ) * a4 + ↑(4:ℕ) * a5 + ↑(4:ℕ) * a6 + ↑(4:ℕ) * a7 + ↑(4:ℕ) * a8 + ↑(4:ℕ) * a9 + ↑(2:ℕ) * a10 + ↑(8:ℕ) * a11 + ↑(8:ℕ) * a12 + ↑(4:ℕ) * a13 + ↑(8:ℕ) * a14 + ↑(4:ℕ) * a15 + ↑(8:ℕ) * a16 + ↑(8:ℕ) * a17 + ↑(4:ℕ) * a18 + ↑(2:ℕ) * a19 + ↑(8:ℕ) * a20 + ↑(8:ℕ) * a21 + ↑(4:ℕ) * a22 + ↑(8:ℕ) * a23 + ↑(4:ℕ) * a24 + ↑(4:ℕ) * a25 + ↑(2:ℕ) * a26 + ↑(8:ℕ) * a27 + ↑(8:ℕ) * a28 + ↑(4:ℕ) * a29 + ↑(2:ℕ) * a30 :=
  coupon 2 (coupon 4 (coupon 8 (coupon 8 (coupon 2 (coupon 4 (coupon 4 (coupon 8 (coupon 4 (coupon 8 (coupon 8 (coupon 2 (coupon 4 (coupon 8 (coupon 8 (coupon 4 (coupon 8 (coupon 4 (coupon 8 (coupon 8 (coupon 2 (coupon 4 (coupon 4 (coupon 4 (coupon 4 (coupon 4 (coupon 4 (coupon 4 (coupon 4 (coupon 4 (coupon 1 (start F) e0) e1) e2) e3) e4) e5) e6) e7) e8) e9) e10) e11) e12) e13) e14) e15) e16) e17) e18) e19) e20) e21) e22) e23) e24) e25) e26) e27) e28) e29) e30

theorem value (p : Pt) (hp : J p) : f p = s277.f p :=
  (restricted_energy p hp).symm.trans <|
    count_sum (cost p)
      (s29.f p) (s36.f p) (s43.f p) (s50.f p) (s57.f p) (s64.f p) (s71.f p) (s78.f p) (s85.f p) (s92.f p) (s101.f p) (s110.f p) (s119.f p) (s128.f p) (s135.f p) (s144.f p) (s153.f p) (s162.f p) (s169.f p) (s179.f p) (s188.f p) (s197.f p) (s207.f p) (s214.f p) (s224.f p) (s231.f p) (s240.f p) (s249.f p) (s258.f p) (s265.f p) (s275.f p)
      (cost0 p) (cost1 p) (cost2 p) (cost3 p) (cost4 p) (cost5 p) (cost6 p) (cost7 p) (cost8 p) (cost9 p) (cost10 p) (cost11 p) (cost12 p) (cost13 p) (cost14 p) (cost15 p) (cost16 p) (cost17 p) (cost18 p) (cost19 p) (cost20 p) (cost21 p) (cost22 p) (cost23 p) (cost24 p) (cost25 p) (cost26 p) (cost27 p) (cost28 p) (cost29 p) (cost30 p)

end Thomson18.Height
