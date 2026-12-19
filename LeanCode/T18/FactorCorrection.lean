import T18.PriceFast
import T18.PriceCore
import T18.GlobalColumns

/-! A histogram bound strengthened by two sparse, graph-dependent Gram matrices.
The price is indexed by the usual class and two integer dot products. -/
noncomputable section
namespace Thomson18.Correction
open Queue Prices Zonal Finset CAP
open scoped RealInnerProductSpace

structure Signs where
  active : ℕ
  sign : ℕ
  width : ℕ

def bitValue (m s k : ℕ) : ℤ :=
  if m.testBit k then if s.testBit k then -1 else 1 else 0

def Signs.data (v : Signs) (i : Label) := slot v.width v.active i.val
def Signs.signs (v : Signs) (i : Label) := slot v.width v.sign i.val

def Signs.F (v : Signs) : Matrix Label Label ℤ :=
  fun k i => bitValue (v.data i) (v.signs i) k.val

def dot (m n s t : ℕ) : ℤ :=
  let active := m &&& n
  (PriceScan.count18 active:ℤ) - 2*(PriceScan.count18 (active &&& (s ^^^ t)):ℤ)

def Signs.entry (v : Signs) (i j : Label) : ℤ :=
  dot (v.data i) (v.data j) (v.signs i) (v.signs j)

theorem count_bits (n : ℕ) : (PriceScan.count18 n:ℤ) =
    ∑ k : Label, if n.testBit k.val then (1:ℤ) else 0 := by
  rw [PriceScan.count_spec, pop_sum, ← Fin.sum_univ_eq_sum_range]
  simp only [Nat.cast_sum, bits_as_if, apply_ite Nat.cast, Nat.cast_zero, Nat.cast_one]

theorem bit_product (m n s t k : ℕ) :
    bitValue m s k * bitValue n t k =
      (if (m &&& n).testBit k then (1:ℤ) else 0)
        - 2 * (if ((m &&& n) &&& (s ^^^ t)).testBit k then (1:ℤ) else 0) := by
  cases h1 : m.testBit k <;> cases h2 : n.testBit k <;>
    cases h3 : s.testBit k <;> cases h4 : t.testBit k <;>
    norm_num [bitValue,h1,h2,h3,h4,Nat.testBit_xor]

theorem gram (v : Signs) (i j : Label) :
    (v.F.transpose * v.F) i j = v.entry i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Signs.F, Signs.entry,dot,bit_product,
    count_bits, sum_sub_distrib, mul_sum]

def fee (v : Signs) := ∑ i : Label, v.entry i i

theorem zone {X : Configuration} (hx : Admissible X) (v : Signs) (l : ℕ) :
    0 ≤ (fee v:ℝ) + pairs (fun i j => 2 * ((v.entry i j:ℝ)*P l ⟪X i,X j⟫)) := by
  simpa only [Matrix.map_apply, gram, fee, Int.cast_sum] using
    projection_pairs (chol_pos v.F) hx l

def offset (u v : ℤ) (t : ℝ) := (2:ℝ)^39 * ((u:ℝ)*t + v*((3*t^2 - 1)/2))

def Bound (c : Column) (k : ℕ) (u v p : ℤ) : Prop :=
  ∀ t, Inside k t → (p:ℝ) + offset u v t ≤ -shareSum c k (shift k t) + c.loss

def score (c : Column) (f g : Signs) (p : Label → Label → ℤ) : ℤ :=
  c.base + pairs p - 2^38*(fee f + fee g)

theorem offset_bound {X : Configuration} (hx : Admissible X) (f g : Signs) :
    -(2^38*((fee f:ℝ)+fee g)) ≤ pairs (fun i j => offset (f.entry i j) (g.entry i j) ⟪X i,X j⟫) :=
  have h := add_nonneg (zone hx f 1) (zone hx g 2)
  have e : (fun i j => offset (f.entry i j) (g.entry i j) ⟪X i,X j⟫) =
      (fun i j => (2:ℝ)^38 * (2*((f.entry i j:ℝ)*P 1 ⟪X i,X j⟫) +
        2*((g.entry i j:ℝ)*P 2 ⟪X i,X j⟫))) := by
    funext i j
    rw [offset,P_first,Basis.P2]
    ring
  by rw [e,pairs_scale,pairs_add]; linarith only [h]

theorem reject {X : Configuration} (hx : Admissible X) (hc : Cover.Trial X)
    (hd : Covers (bins true X) X)
    (f g : Signs) (p : Label → Label → ℤ) (j : Fin 9)
    (hb : ∀ a b, a < b → Bound (columns j) (bins true X a b) (f.entry a b) (g.entry a b) (p a b))
    (hs : 0 ≤ score (columns j) f g p) : U < energy X :=
  let c := columns j
  have hm := pairs_le (f := fun a b => (p a b:ℝ) + offset (f.entry a b) (g.entry a b) ⟪X a,X b⟫)
    (g := fun a b => -shareSum c (bins true X a b) (shift (bins true X a b) ⟪X a,X b⟫) + c.loss)
    (fun a b h => hb a b h _ (hd a b h).2.2)
  have hp : (pairs (fun _ _ => (c.loss:ℝ))) = 153*c.loss := by
    have e := pair_trace (fun _ _ => (c.loss:ℝ)) (fun _ _ => rfl)
    simp only [pairs_scale, sum_const, card_univ, Label, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at e
    linarith
  have hst : (0:ℝ) ≤ c.base + pairs (fun a b => (p a b:ℝ)) - (2:ℝ)^38*((fee f:ℝ)+fee g) := by
    have ht : (0:ℝ) ≤ (score (columns j) f g p : ℝ) := by exact_mod_cast hs
    simpa only [score, Int.cast_add, Int.cast_mul, Int.cast_sub, cast_pairs,
      Int.cast_pow, Int.cast_ofNat, c] using ht
  have hg : (c.base:ℝ) + (charge c (bins true X) X + 153*(c.loss:ℝ)) < 2^49*(energy X-U) :=
    hc true j
  by rw [pairs_add,pairs_add,hp] at hm; unfold charge at hg; linarith only [offset_bound hx f g, hm, hg, hst]

end Thomson18.Correction

