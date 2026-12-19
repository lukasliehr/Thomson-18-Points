import T18.MatrixPair
import T18.MatrixTarget

/-! # Real entry bounds from the interval tests -/
namespace Thomson18.LocalMatrix
open scoped RealInnerProductSpace
noncomputable section
variable {X : Configuration}

theorem eKr (k l : Fin 3) {x : Ball} {u : ℝ} (h : E x u) :
    E (kr k l x) (if k = l then u else 0) :=
  if he : k = l then by simpa [kr, Nat.beq_eq, he] using h
  else by simpa only [kr, Nat.beq_eq, ← Fin.ext_iff, if_neg he] using e0

theorem eRot (h : Inside X) (i : Label) (k : Fin 3) (j : Label) (l : Fin 3) :
    E (rot i k j l) (rotation X i k j l) :=
  eMinus (eKr k l (eProd h i j)) (eTimes (h.1 i l) (h.1 j k))

theorem eRadial (h : Inside X) (i : Label) (k l : Fin 3) (t : Label) :
    E (diagTerm i k l t) (radialPair X i k l t) :=
  if he : i = t then by simpa [diagTerm, radialPair, Nat.beq_eq, he] using e0
  else
    let bt := coefficient_bounds h i t he
    have hp := eMinus (eTimes (eTimes bt.1 (h.1 t k)) (h.1 t l))
      (eKr k l (eTimes (eProd h i t) bt.2))
    by simpa only [diagTerm, radialPair, Nat.beq_eq, ← Fin.ext_iff, if_neg he] using hp

theorem eSum (h : Inside X) (i : Label) (k l : Fin 3) :
    E (bs (diagTerm i k l) 18) (∑ t, radialPair X i k l t) :=
  let g (n : ℕ) := if hn : n < 18 then radialPair X i k l ⟨n,hn⟩ else 0
  have hg : ∀ n, n < 18 → E (diagTerm i k l n) (g n) :=
    fun n hn => by simpa only [g, dif_pos hn] using eRadial h i k l ⟨n,hn⟩
  have eq : (∑ t, radialPair X i k l t) = ∑ n ∈ Finset.range 18, g n :=
    calc
      _ = ∑ t : Label, g t :=
        Finset.sum_congr rfl fun t _ => by simp [g, t.isLt]
      _ = _ := Fin.sum_univ_eq_sum_range g 18
  eq.symm ▸ bs_sound (diagTerm i k l) g 18 hg

theorem eBlock (h : Inside X) (i : Label) (k : Fin 3) (j : Label) (l : Fin 3) :
    E (block i k j l)
      (interaction X i k j l - (if i = j then if k = l then 2092 / 100000 else 0 else 0)) :=
  if he : i = j then
    have hd := eMinus (ePlus (eTimes (eTimes e480 (h.1 i k)) (h.1 i l)) (eSum h i k l))
      (eKr k l eShift)
    by simpa [block, interaction, Nat.beq_eq, he] using hd
  else
    let bt := coefficient_bounds h i j he
    have hp := ePlus (eTimes (eTimes bt.1 (h.1 j k)) (h.1 i l)) (eKr k l bt.2)
    by simpa only [block, interaction, Nat.beq_eq, ← Fin.ext_iff, if_neg he, sub_zero] using hp

theorem eValue (h : Inside X) (r c : Fin 54) :
    E (value r c) (H X r c - if r = c then 2092 / 100000 else 0) :=
  let i := (unstack r).1
  let k := (unstack r).2
  let j := (unstack c).1
  let l := (unstack c).2
  have key : (if i = j then if k = l then (2092:ℝ) / 100000 else 0 else 0) =
      if r = c then 2092 / 100000 else 0 := by
    simp only [← ite_and, show (i = j ∧ k = l) ↔ r = c from
      Prod.ext_iff.symm.trans unstack.injective.eq_iff]
  have he := ePlus (eRot h i k j l) (eBlock h i k j l)
  show E (plus (rot i k j l) (block i k j l))
    (rotation X i k j l + interaction X i k j l - if r = c then 2092 / 100000 else 0) from
    by simpa only [key, ← add_sub_assoc] using he

theorem deviation (h : Inside X) (r c : Fin 54) :
    |(H X r c - if r = c then 2092 / 100000 else 0) - G r c / 2^24| ≤ 1 / 2^23 :=
  let ok := all_sound entry_check r c
  have bound := eContain (eValue h r c) ok rfl
  have h₀ : |(H X r c - if r = c then 2092 / 100000 else 0) * 2^48 -
      (((target r c).1:ℝ) - bias)| ≤ (↑(33554432:ℕ):ℝ) := bound
  have h₁ : |(H X r c - if r = c then 2092 / 100000 else 0) * 2^48 -
      G r c * 2^24| ≤ 33554432 := by simpa only [target_G, Nat.cast_ofNat] using h₀
  abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1], by linarith only [(abs_le.mp h₁).2]⟩

end
end Thomson18.LocalMatrix

