import T18.GraphBoundsMixed
import T18.QueueReduction

/-! Transport any four distinct marked labels to 0,1,2,3 before using
the two-class arithmetic. No permutation of distinct vertices is assumed. -/
noncomputable section
namespace Thomson18.Crossing
open scoped RealInnerProductSpace
open Finset

open Queue
namespace Price

private theorem unchanged {σ : Equiv.Perm Label} {a b i j : Label}
    (hi : σ a = i) (hab : a ≠ b) (hij : i ≠ j) :
    (σ.trans (Equiv.swap (σ b) j)) a = i :=
  (Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hab)
    (fun e => hij (hi.symm.trans e))).trans hi

theorem order_four (i j k l : Label) (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ∃ σ : Equiv.Perm Label, σ 0 = i ∧ σ 1 = j ∧ σ 2 = k ∧ σ 3 = l :=
  let p := Equiv.swap 0 i
  have hp : p 0 = i := Equiv.swap_apply_left _ _
  let q := p.trans (Equiv.swap (p 1) j)
  have qi : q 0 = i := unchanged hp (by decide) hij
  have qj : q 1 = j := Equiv.swap_apply_left _ _
  let r := q.trans (Equiv.swap (q 2) k)
  have ri : r 0 = i := unchanged qi (by decide) hik
  have rj : r 1 = j := unchanged qj (by decide) hjk
  have rk : r 2 = k := Equiv.swap_apply_left _ _
  ⟨r.trans (Equiv.swap (r 3) l), unchanged ri (by decide) hil, unchanged rj (by decide) hjl,
    unchanged rk (by decide) hkl, Equiv.swap_apply_left _ _⟩

def Cap (Y : Configuration) :=
  ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ≤ 0.744

def TestFour : Prop :=
  ∀ Y, Competitive Y → Cap Y →
    Constraints ⟪Y 0,Y 1⟫ ⟪Y 2,Y 3⟫ ⟪Y 0,Y 2⟫ ⟪Y 0,Y 3⟫ ⟪Y 1,Y 2⟫ ⟪Y 1,Y 3⟫ →
    0.72 ≤ ⟪Y 0,Y 1⟫ + ⟪Y 2,Y 3⟫ → 120.084736798 < energy Y

theorem to_mixed (h : TestFour) {Y : Configuration}
    (hy : Competitive Y) (hc : Cap Y) : MixedTest Y :=
  fun i j k l hij hkl hik hil hjk hjl hg ht =>
    let ⟨σ,a,b,c,d⟩ := order_four i j k l hij hkl hik hil hjk hjl
    have hs : Cap (Y ∘ σ) := fun _ _ hn => hc _ _ (σ.injective.ne hn)
    (h _ (competitive_perm hy σ) hs
      (by simpa only [Function.comp_apply,a,b,c,d] using hg)
      (by simpa only [Function.comp_apply,a,b,c,d] using ht)).trans_eq (perm_energy Y σ)

end Price

end Thomson18.Crossing

