import T18.LabelledPair

/-! Connecting pair and cost checks to a single set of witness data. -/
noncomputable section
namespace Thomson18.Labelled.K
open Queue MvPolynomial

def cost (n : ℕ) (a : F) : Bool :=
  Nat.ble (10^30*a.pos) (10^30*a.neg + n * a.den) &&
    zeroTest (a - divide (dif a.pos a.neg) a.den)

theorem cost_sound {n : ℕ} {a : F} (h : cost n a = true) :
    10^30 * eval (0 : Vector3) a.poly ≤ (n : ℝ) :=
  have hh := Bool.and_eq_true_iff.mp h
  have hr : 10^30 * (a.pos:ℝ) ≤ 10^30 * a.neg + (n:ℝ) * a.den :=
    by exact_mod_cast Nat.ble_eq.mp hh.1
  have hz := zero_sound line_good hh.2
  have hp : (0:ℝ) < a.den := Nat.cast_pos.mpr a.dpos
  by
    rw [poly_sub,poly_divide _ _ a.dpos,poly_dif] at hz
    rw [sub_eq_zero.mp hz,map_mul,eval_C,eval_C,inv_mul_eq_div,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [hr]

structure Claims where
  raw : Raw
  L : Ledger
  w : ℕ
  pen : Bool
  list : List Minor

namespace Claims

def rootE (s : Claims) (i : Label) : F := s.raw.rootE s.w i i i (nat 1) (nat 1) (nat 1)
def labelE (s : Claims) (i : Label) : F := s.raw.legPart i i (nat 1)
def costOK (s : Claims) := allV fun i =>
  cost (Labelled.slot s.L.roots i.val) (s.rootE i) &&
  cost (Labelled.slot s.L.traces i.val) (s.labelE i)

def minor (s : Claims) (i j : Label) :=
  s.list.getD (pairNo (min i j) (max i j)) ⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩,0,0,0,0,0,0,0⟩

def row (s : Claims) (i : Label) :=
  allV fun j => if i == j then true else
    (s.minor i j).test (s.L.edge (min i j) (max i j)).1 (s.L.loss i.val j.val)
      (s.raw.pLhs s.L s.w s.pen i j)

def All (s : Claims) : Prop := ∀ i, s.row i = true

theorem roots {s : Claims} (h : s.costOK = true) (i : Label) :
    10^30 * (s.raw.data s.w).rootCost i ≤ s.L.rawRoot i :=
  have hc := cost_sound (Bool.and_eq_true_iff.mp (allV_sound h i)).1
  by simpa only [rootE,Raw.poly_rootE,poly_nat,Nat.cast_one,map_one,Data.rootCost,
    Ledger.rawRoot] using hc

theorem labels {s : Claims} (h : s.costOK = true) (i : Label) :
    10^30 * (s.raw.data s.w).labelCost i ≤ s.L.rawZ i :=
  have hc := cost_sound (Bool.and_eq_true_iff.mp (allV_sound h i)).2
  by simpa only [labelE,s.raw.poly_legPart i i s.w (nat 1),poly_nat,Nat.cast_one,map_one,
    Data.labelCost,Data.zonalPoly,map_sum,map_mul,eval_C,eval_legendre,Zonal.P_one,mul_one,
    Ledger.rawZ] using hc

theorem test {s : Claims} (h : s.All) {i j : Label} (hij : i ≠ j) :
    (s.minor i j).test (s.L.edge (min i j) (max i j)).1 (s.L.loss i.val j.val)
      (s.raw.pLhs s.L s.w s.pen i j) = true :=
  by simpa only [beq_iff_eq,if_neg hij] using allV_sound (h i) j

def pair (s : Claims) (i j : Label) := (s.minor i j).witness

set_option maxHeartbeats 1800000 in
theorem complete (s : Claims) {b : ℕ} (hv : s.L.valid s.w b = true)
    (ht : s.raw.ForAll s.w s.L) (hc : s.costOK = true) (ha : s.All) :
    Ledger.Realized hv (extraU s.pen) :=
  let h := (Bool.and_eq_true_iff.mp hv).1
  let ⟨T, hT⟩ := Raw.witnesses h ht
  let forms : Ledger.Forms := ⟨s.raw.data s.w, s.pair,T⟩
  let S := Ledger.sheet h forms
  have hp (i j : Vertex) (hij : i ≠ j) :
      S.PairCheck (extraU s.pen) i j ∧ 10^30 * S.ε i j ≤ s.L.rawLoss i j :=
    have hr := (Ledger.entry h (Ledger.min_lt_max hij)).2.1
    have hh := Minor.sound (test ha hij) hr
    have hd := (Raw.chord_ne h hij).1
    ⟨(s.raw.poly_pLhs h s.pen hij).symm.trans hh.1,
      by simpa only [Sheet.ε,S,forms,Ledger.sheet,hd,pair,Ledger.rawLoss] using hh.2⟩
  ⟨forms, fun i j hij => (hp i j hij).1,(hT s.pair).1,(hT s.pair).2,
    fun i j hij => (hp i j hij).2,roots hc,labels hc⟩

end Claims
end Thomson18.Labelled.K
