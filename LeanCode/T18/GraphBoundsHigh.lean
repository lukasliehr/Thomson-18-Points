import T18.GraphBounds
import T18.GraphBoundsSpan

/-! A direct proof of the sparse-neighbour rule in Section 5.4.

For a high nonedge xy and any common neighbour k, the strengthened
triangle xky uses only two contacts and the arc xy. If the edge xk had
two ordinary common neighbours then those two apices together with y
would violate the opposite-side lemma. Thus xk is sparse. Interchanging
x and y gives two sparse edges for each ordinary common neighbour. -/
noncomputable section
namespace Thomson18.Queue
open scoped RealInnerProductSpace Classical
open Finset

open Thomson18.Crossing

variable {Y : Configuration} {i j k p : Label}

theorem Contact.flip (h : Contact Y i j) : Contact Y j i :=
  ⟨h.1.symm,by rw [real_inner_comm]; exact h.2⟩

theorem apex_of_both (h : p ∈ both Y i j) : Apex Y i j p :=
  have he := (mem_filter.mp h).2
  ⟨he.1.1, he.2.1, (show (0.35:ℝ) ≤ 37/100 by norm_num).trans he.1.2,
    (show (0.37:ℝ) ≤ 37/100 by norm_num).trans he.2.2⟩

theorem edge_two (hs : Scene Y) (he : Contact Y i j) : (both Y i j).card ≤ 2 :=
  le_of_not_gt fun h =>
    let ⟨_,_,_,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
    no_three hs he.1 ((show (0.37:ℝ) ≤ 37/100 by norm_num).trans he.2)
      (apex_of_both ha) (apex_of_both hb) (apex_of_both hc) hab hac hbc

theorem thin_of_high (hs : Scene Y) (he : i ≠ j) (hn : ¬ Contact Y i j)
    (ht : 35/100 ≤ ⟪Y i,Y j⟫) (hik : Contact Y i k) (hjk : Contact Y j k) :
    thin Y i k :=
  have hap : Apex Y i k j :=
    ⟨he,hjk.1.symm,(show (0.35:ℝ) ≤ 35/100 by norm_num).trans ht,
      (show (0.37:ℝ) ≤ 37/100 by norm_num).trans hjk.flip.2⟩
  have notJ : ∀ p ∈ both Y i k, j ≠ p :=
    fun p hp eq => hn (eq.symm ▸ (mem_filter.mp hp).2.1)
  ⟨hik, card_le_one.mpr fun p hp q hq => Classical.byContradiction fun hpq =>
    no_three hs hik.1 ((show (0.37:ℝ) ≤ 37/100 by norm_num).trans hik.2)
      hap (apex_of_both hp) (apex_of_both hq) (notJ p hp) (notJ q hq) hpq⟩

theorem high_subset (hs : Scene Y) (he : i ≠ j) (hn : ¬ Contact Y i j)
    (ht : 35/100 ≤ ⟪Y i,Y j⟫) :
    both Y i j ⊆ thinBoth Y i j :=
  fun _ h =>
    have h₁ := (mem_filter.mp h).2
    mem_filter.mpr ⟨mem_univ _,thin_of_high hs he hn ht h₁.1 h₁.2,
      thin_of_high hs he.symm (fun h => hn h.flip)
        (by rw [real_inner_comm]; exact ht) h₁.2 h₁.1⟩

/-- Remaining output of Section 3. This excludes the specified *closed* bands. -/
structure Marked (Y : Configuration) : Prop where
  cap : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ≤ 744/1000
  zero : ∀ i j, i ≠ j → (both Y i j).card = 0 →
    ⟪Y i,Y j⟫ < -18/100 ∨ 60/100 < ⟪Y i,Y j⟫
  one : ∀ i j, i ≠ j → (both Y i j).card = 1 →
    ⟪Y i,Y j⟫ < 25/100 ∨ 45/100 < ⟪Y i,Y j⟫

theorem Marked.two (hm : Marked Y) (he : i ≠ j) (hn : ¬ Contact Y i j)
    (ht : 35/100 ≤ ⟪Y i,Y j⟫) : 2 ≤ (both Y i j).card :=
  have hu : ⟪Y i,Y j⟫ < 37/100 := lt_of_not_ge fun h => hn ⟨he,h⟩
  have h₀ : (both Y i j).card ≠ 0 := fun e =>
    (hm.zero _ _ he e).elim (fun h => by linarith only [h,ht]) (fun h => by linarith only [h,hu])
  have h₁ : (both Y i j).card ≠ 1 := fun e =>
    (hm.one _ _ he e).elim (fun h => by linarith only [h,ht]) (fun h => by linarith only [h,hu])
  by omega

theorem Marked.scene (hm : Marked Y) (ha : Admissible Y)
    (hc : MixedTest Y) (hu : energy Y ≤ U) : Scene Y :=
  ⟨ha,fun i j h => (hm.cap i j h).trans (by norm_num), noncrossing ha hm.cap hc hu⟩

theorem Marked.geometric (hm : Marked Y) (ha : Admissible Y)
    (hc : MixedTest Y) (hu : energy Y ≤ U) : Geometric Y :=
  ⟨hm.cap,hm.zero,hm.one,fun _ _ he hn ht =>
    (hm.two he hn ht).trans (card_le_card (high_subset (hm.scene ha hc hu) he hn ht))⟩

theorem fits_of_marked {g : ℕ} (ha : Admissible Y) (hm : Marked Y)
    (hc : MixedTest Y) (hu : energy Y ≤ U) (hg : g ∈ queue) (he : Realizes Y g) :
    ∃ r ∈ records, r.graph = g ∧ ∃ σ : Equiv.Perm Label, Fits r.box (Y ∘ σ) :=
  fits_of_graph ha (hm.geometric ha hc hu) hg he

#print axioms fits_of_marked

end Thomson18.Queue

