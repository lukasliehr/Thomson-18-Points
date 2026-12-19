import T18.DrawingDegrees

/-!
The five affine checks and the two valence margins. All constants are
integer numerators, transcribed from the indicated JSON data. The
polynomial and zonal estimates feeding these sums are separate inputs.
-/

noncomputable section
namespace Thomson18.DrawingCounts
open scoped RealInnerProductSpace

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  constant : ℤ
  zonal : List ℤ
  allowance : ℤ

def poleNum (d a b c r : ℕ) : ℕ :=
  (d*(d-1)/2) * a + d*(17-d)*b + ((17-d)*(16-d)/2)*c + (17*16*15/6)*r

def p3 := poleNum 3 19456290975004 25735658652626 28796829358244 44179534409101
def p7 := poleNum 7 34346850490867 25114271852652 22036606711055 44603273416883

def pole3 : ℝ := (p3 : ℝ)/2^48
def pole7 : ℝ := (p7 : ℝ)/2^48

theorem margin3 : 120.08833538 < pole3 := by
  norm_num [pole3, show p3 = 33801861406124188 by decide +kernel]
theorem margin7 : 120.08582969 < pole7 := by
  norm_num [pole7, show p7 = 33801156115471762 by decide +kernel]

structure ValenceSums (Y : Configuration) : Prop where
  low : ∀ i (A : Finset Label), i ∉ A → A.card = 3 →
    (∀ j, j ≠ i → j ∉ A → ⟪Y i,Y j⟫ ≤ 0.37) → pole3 ≤ energy Y
  high : ∀ i (A : Finset Label), i ∉ A → A.card = 7 →
    (∀ j ∈ A, 0.37 ≤ ⟪Y i,Y j⟫) → pole7 ≤ energy Y

theorem ValenceSums.poles {Y : Configuration} (h : ValenceSums Y) : PoleTests Y :=
  ⟨fun i A hi ha hA => margin3.trans_le (h.low i A hi ha hA),
   fun i A hi ha hA => margin7.trans_le (h.high i A hi ha hA)⟩

namespace Row
variable {Y : Configuration}

def squareSum (r : Row) : ℤ := (r.zonal.map fun z => z*z).sum

def Trial (r : Row) (s : DrawingStats Y) : Prop :=
  816 * ((r.constant : ℝ) / 2^49 - r.allowance / 10^9) -
    18 * ((r.squareSum : ℝ) / 2^98) ≤
  energy Y + (r.a : ℝ) / 2^49 * s.edges + (r.b : ℝ) / 2^49 * s.triangles +
    (r.c : ℝ) / 2^49 * wedges Y + (r.d : ℝ) / 2^49

def Charge (r : Row) (s : DrawingStats Y) : Prop :=
  (816*r.constant*2^49 - 18*r.squareSum)*10^9 - (816*r.allowance + 120084467448)*2^98 ≤
  (r.a*s.edges + r.b*s.triangles + r.c*wedges Y + r.d)*10^9*2^49

theorem charge_of_trial {r : Row} {s : DrawingStats Y}
    (hu : energy Y ≤ U) (h : r.Trial s) : r.Charge s :=
  have hu' : energy Y ≤ 120084467448 / 10^9 := hu
  have h' : (816*(r.constant : ℝ)*2^49 - 18*r.squareSum)*10^9 -
      (816*(r.allowance : ℝ) + 120084467448)*2^98 ≤
      ((r.a : ℝ)*s.edges + (r.b : ℝ)*s.triangles + (r.c : ℝ)*wedges Y + r.d)*10^9*2^49 := by
    unfold Trial at h
    linarith only [h,hu']
  by
    unfold Charge
    exact_mod_cast h'

def threshold (r : Row) : ℤ :=
  (816*r.constant*2^49 - 18*r.squareSum)*10^9 - (816*r.allowance + 120084467448)*2^98 -
    (r.d - 64*r.b - 270*r.c)*10^9*2^49

/-- Converting to the H and V variables with an integer lower threshold
retains strictness since the unrounded lower endpoint exceeds L. -/
theorem strict_of_charge {r : Row} {s : DrawingStats Y} (h : r.Charge s)
    {A B D L : ℤ}
    (hok : r.a + 2*r.b + 10*r.c = A ∧ r.b = B ∧ r.c = D ∧ L * 10^9 * 2^49 < r.threshold) :
    L < A * s.edges + B * H s + D * V s :=
  have ht : L * 10^9 * 2^49 < r.threshold := hok.2.2.2
  have hw : r.threshold ≤
      ((r.a + 2*r.b + 10*r.c) * s.edges + r.b * H s + r.c * V s) * 10^9 * 2^49 := by
    unfold Charge at h
    unfold threshold H V
    linarith only [h]
  have hf := ht.trans_le hw
  by
    rw [hok.1,hok.2.1,hok.2.2.1] at hf
    linarith only [hf]

def dH : Row := ⟨25059351392754, -12529675696377, 0, -801899244568140, 82831594861380,
  [3085351590113, 149190836091, 286105206767, 37674825110, 47951354297, 14753166814, 2226144015, 2538135359, 5482719618, 8179702632, 8328218216, 4833670577, 4727035994, 3187265586, 2917558316, 3547943547, 4364033725, 10687402515], 2500⟩

def gm : Row := ⟨3845231417648, 0, 0, 0, 83064579388237,
  [23961736882110, 1038479843461, 1655143645146, 291781887176, 255718467011, 67186934211, 12009807975, 14245256105, 29733467585, 32048248560, 47191836811, 25946773718, 37196740199, 17118814512, 14485552455, 19893596035, 23660912817, 56386220569], 2300⟩

def hv : Row := ⟨17659819811653, 0, -1765981981165, -476815134914627, 82833998447249,
  [8686650376611, 508068625568, 1262708890776, 133183871737, 132633881642, 37458351322, 6041991895, 7299446231, 14697549323, 16310969129, 24220722264, 14004029908, 14969091185, 8589197750, 7864910875, 9644388716, 11587102392, 69138066561], 1000⟩

def hvm : Row := ⟨22180507727341, 0, -2410924752972, -650949683302399, 82718616033429,
  [2218616528003, 128868841731, 246068478528, 32393779566, 34979911400, 9352166784, 1560144471, 1863617061, 3796856366, 4186496651, 6477325613, 3494628987, 4018197070, 2107420100, 2188398507, 2235675336, 3577530231, 8361042909], 2650⟩

def widemd : Row := ⟨15935135115501, -1434342170418, -1194054791600, -414192692638826, 82897687322202,
  [8689285193914, 262953482522, 740388169829, 69908954619, 65371873509, 17803951502, 3066681106, 3704935064, 7241329826, 8313141733, 11906164542, 6840778520, 8471702552, 4460480728, 3722694498, 4947926850, 6768723510, 12485067982, 10020423102, 5736879764, 4504387663, 4161967047, 5181490622, 8149146349], 770⟩

end Row

structure CountSums {Y : Configuration} (s : DrawingStats Y) : Prop where
  dH : Row.dH.Trial s
  gm : Row.gm.Trial s
  hv : Row.hv.Trial s
  hvm : Row.hvm.Trial s
  widemd : (∀ i, degree Y i ≤ 5) → EdgeCommon Y → Row.widemd.Trial s

set_option maxHeartbeats 900000 in
theorem CountSums.tests {Y : Configuration} {s : DrawingStats Y}
    (h : CountSums s) (hu : energy Y ≤ U) : CountTests s :=
  have h₁ := Row.strict_of_charge (A := 0) (B := -12529675696377) (D := 0)
    (L := -12420211895304) (Row.charge_of_trial hu h.dH) (by decide +kernel)
  have h₂ := Row.strict_of_charge (A := 3845231417648) (B := 0) (D := 0)
    (L := 159608899169188) (Row.charge_of_trial hu h.gm) (by decide +kernel)
  have h₃ := Row.strict_of_charge (A := 3) (B := 0) (D := -1765981981165)
    (L := -11935337543642) (Row.charge_of_trial hu h.hv) (by decide +kernel)
  have h₄ := Row.strict_of_charge (A := -1928739802379) (B := 0) (D := -2410924752972)
    (L := -104531931654706) (Row.charge_of_trial hu h.hvm) (by decide +kernel)
  have h₅ := fun hd hc => Row.strict_of_charge (A := 1125902858665)
    (B := -1434342170418) (D := -1194054791600) (L := 40179528029762)
    (Row.charge_of_trial hu (h.widemd hd hc)) (by decide +kernel)
  ⟨by linarith only [h₁], by linarith only [h₂], by linarith only [h₃],
   by linarith only [h₄], fun hd hc => by linarith only [h₅ hd hc]⟩

end Thomson18.DrawingCounts

#print axioms Thomson18.DrawingCounts.ValenceSums.poles
#print axioms Thomson18.DrawingCounts.CountSums.tests

