import T18.LabelledFive
import T18.LabelledArith

/-! The actual stored chord witnesses give intervals for both orientations
of each edge. A harmless placeholder segment for coincident labels is
never consulted by the pair or triple checks. -/
noncomputable section
namespace Thomson18.Labelled
open Queue

structure Segments where
  prod : Span
  dist : Chord prod

def dummy : Segments where
  prod := ⟨-1,0,by norm_num⟩
  dist := ⟨⟨1,2,by norm_num⟩,by norm_num,by norm_num,by norm_num⟩

namespace Ledger

theorem entry {t : Ledger} {w : Nat} (h : t.chordCheck w = true) {i j : Vertex} (hij : i < j) :
    let ab := ends w i j
    let ss := t.edge i j
    ab.1 < ab.2 ∧ 0 < ss.1 ∧ ss.1 < ss.2 ∧
    ss.1 ^ 2 * 10^9 + 2 * ab.2 * 2^120 ≤ 4 * 10^9 * 2^120 ∧
    4 * 10^9 * 2^120 ≤ ss.2^2 * 10^9 + 2 * ab.1 * 2^120 :=
  have he := Nat.blt_eq.mpr (show i.val < j.val from hij)
  by simpa only [he,if_true,Bool.and_eq_true_iff,Nat.ble_eq,Nat.blt_eq] using allPairs_sound h i j

def productSpan (a b : Nat) (h : a < b) : Span :=
  ⟨(a:ℝ)/10^9 - 1, (b:ℝ)/10^9 - 1,
   by linarith only [show (a:ℝ) < b from Nat.cast_lt.mpr h]⟩

def segment {a b u v : Nat}
    (h : a < b ∧ 0 < u ∧ u < v ∧
      u^2 * 10^9 + 2*b*2^120 ≤ 4*10^9*2^120 ∧
      4*10^9*2^120 ≤ v^2 * 10^9 + 2*a*2^120) : Segments :=
  have h₀ : (u:ℝ)^2 * 10^9 + 2*b*2^120 ≤ 4*10^9*2^120 := by exact_mod_cast h.2.2.2.1
  have h₁ : 4*10^9*2^120 ≤ (v:ℝ)^2 * 10^9 + 2*a*2^120 := by exact_mod_cast h.2.2.2.2
  ⟨productSpan a b h.1,
   ⟨⟨(u:ℝ)/2^60, (v:ℝ)/2^60,
     div_lt_div_of_pos_right (Nat.cast_lt.mpr h.2.2.1) (by norm_num)⟩,
     div_pos (Nat.cast_pos.mpr h.2.1) (by norm_num),
     show ((u:ℝ)/2^60)^2 ≤ 2 - 2*((b:ℝ)/10^9 - 1) from by linarith only [h₀],
     show 2 - 2*((a:ℝ)/10^9 - 1) ≤ ((v:ℝ)/2^60)^2 from by linarith only [h₁]⟩⟩

theorem min_lt_max {i j : Vertex} (h : i ≠ j) : min i j < max i j :=
  (lt_or_gt_of_ne h).elim
    (fun h => by simpa only [min_eq_left h.le,max_eq_right h.le] using h)
    (fun h => by simpa only [min_eq_right h.le,max_eq_left h.le] using h)

def select {t : Ledger} {w : Nat} (h : t.chordCheck w = true) (i j : Vertex) : Segments :=
  if e : i ≠ j then segment (entry h (min_lt_max e)) else dummy

/-- The only undischarged inputs are the shared polynomial data and their
per-type identities. The interval and denominator proofs are automatic. -/
structure Forms where
  data : Data
  pair : Label → Label → Witness
  triple : Label → Label → Label → Witness

def sheet {t : Ledger} {w : Nat} (h : t.chordCheck w = true) (f : Forms) : Sheet where
  data := f.data
  I i j := (select h i j).prod
  chord i j := (select h i j).dist
  pair := f.pair
  triple := f.triple

theorem covers {t : Ledger} {w : Nat} (h : t.chordCheck w = true) (f : Forms) :
    (sheet h f).Covers w :=
  fun i j hij => by
    simp only [sheet,select,dif_pos hij,segment,productSpan,sub_add_cancel,
      div_mul_cancel₀ _ (show (10:ℝ)^9 ≠ 0 by norm_num),le_refl,and_self]

end Ledger
end Thomson18.Labelled
