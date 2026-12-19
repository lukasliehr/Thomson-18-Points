import T18.FactorTinyGram
import T18.FactorTinyLookup

/-! Soundness of simultaneous first and second degree corrections.
The two Gram factors have 18 and 9 rows. -/
noncomputable section
namespace Thomson18.Tiny
open Queue Prices Zonal Finset CAP
open Correction (Bound offset)
open scoped RealInnerProductSpace
set_option Elab.async false

def fee (n r : ℕ) : ℤ := ∑ i, dot n r i i

theorem zone {X : Configuration} (hx : Admissible X) (n r l : ℕ) :
    0 ≤ (fee n r:ℝ) + pairs (fun i j => 2 * ((dot n r i j:ℝ)*P l ⟪X i,X j⟫)) := by
  simpa only [Matrix.map_apply,dot,fee,Int.cast_sum] using projection_pairs (chol_pos (F n r)) hx l

def score (c : Column) (f g : ℕ) (p : Label → Label → ℤ) : ℤ :=
  c.base + pairs p - 2^38*(fee f 18 + fee g 9)

theorem offset_bound {X : Configuration} (hx : Admissible X) (f g : ℕ) :
    -(2^38*((fee f 18:ℝ)+fee g 9)) ≤ pairs (fun i j => offset (dot f 18 i j) (dot g 9 i j) ⟪X i,X j⟫) :=
  have h := add_nonneg (zone hx f 18 1) (zone hx g 9 2)
  have e : (fun i j => offset (dot f 18 i j) (dot g 9 i j) ⟪X i,X j⟫) =
      (fun i j => (2:ℝ)^38 * (2*((dot f 18 i j:ℝ)*P 1 ⟪X i,X j⟫) +
        2*((dot g 9 i j:ℝ)*P 2 ⟪X i,X j⟫))) := by
    funext i j
    rw [offset,P_first,Basis.P2]
    ring
  by rw [e,pairs_scale,pairs_add]; linarith only [h]

theorem reject {X : Configuration} (hx : Admissible X) (hc : Cover.Trial X)
    (hd : Covers (bins true X) X)
    (f g : ℕ) (p : Label → Label → ℤ) (j : Fin 9)
    (hb : ∀ a b, a < b → Bound (columns j) (bins true X a b) (dot f 18 a b) (dot g 9 a b) (p a b))
    (hs : 0 ≤ score (columns j) f g p) : U < energy X :=
  let c := columns j
  have hm := pairs_le (f := fun a b => (p a b:ℝ) + offset (dot f 18 a b) (dot g 9 a b) ⟪X a,X b⟫)
    (g := fun a b => -shareSum c (bins true X a b) (shift (bins true X a b) ⟪X a,X b⟫) + c.loss)
    (fun a b h => hb a b h _ (hd a b h).2.2)
  have hp : (pairs (fun _ _ => (c.loss:ℝ))) = 153*c.loss := by
    have e := pair_trace (fun _ _ => (c.loss:ℝ)) (fun _ _ => rfl)
    simp only [pairs_scale, sum_const, card_univ, Label, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at e
    linarith
  have hst : (0:ℝ) ≤ c.base + pairs (fun a b => (p a b:ℝ)) - (2:ℝ)^38*((fee f 18:ℝ)+fee g 9) := by
    have ht : (0:ℝ) ≤ (score (columns j) f g p : ℝ) := by exact_mod_cast hs
    simpa only [score, Int.cast_add, Int.cast_mul, Int.cast_sub, cast_pairs,
      Int.cast_pow, Int.cast_ofNat, c] using ht
  have hg : (c.base:ℝ) + (charge c (bins true X) X + 153*(c.loss:ℝ)) < 2^49*(energy X-U) :=
    hc true j
  by rw [pairs_add,pairs_add,hp] at hm; unfold charge at hg; linarith only [offset_bound hx f g, hm, hg, hst]

end Thomson18.Tiny

