import T18.DrawingThree
import T18.DrawingAngles

/-! Sorting the four common neighbours by their signed mean angle. -/

noncomputable section
open Finset
namespace Thomson18.Drawing.Lens

theorem ordered_four (s : Finset Label) (hs : s.card = 4) (f : Label → ℝ) :
    ∃ a b c d, s = {a,b,c,d} ∧ a ≠ b ∧ b ≠ c ∧ c ≠ d ∧
      f a ≤ f b ∧ f b ≤ f c ∧ f c ≤ f d :=
  have ⟨a,ha,ha'⟩ := exists_min_image s f (card_pos.mp (by omega))
  have h₁ : (s.erase a).card = 3 := by rw [card_erase_of_mem ha,hs]
  have ⟨b,hb,hb'⟩ := exists_min_image (s.erase a) f (card_pos.mp (by omega))
  have h₂ : ((s.erase a).erase b).card = 2 := by rw [card_erase_of_mem hb,h₁]
  have ⟨i,j,hij,he⟩ := card_eq_two.mp h₂
  have ho : ∃ c d, ((s.erase a).erase b) = {c,d} ∧ c ≠ d ∧ f c ≤ f d :=
    (le_total (f i) (f j)).elim
      (fun h => ⟨i,j,he,hij,h⟩)
      (fun h => ⟨j,i,he.trans (pair_comm _ _),hij.symm,h⟩)
  have ⟨c,d,hcd,hne,hf⟩ := ho
  have hc : c ∈ ((s.erase a).erase b) := by simp [hcd]
  have seq : s = {a,b,c,d} :=
    calc
      _ = insert a (s.erase a) := (insert_erase ha).symm
      _ = insert a (insert b ((s.erase a).erase b)) := congrArg (insert a) (insert_erase hb).symm
      _ = _ := by rw [hcd]
  ⟨a,b,c,d,seq,(mem_erase.mp hb).1.symm,(mem_erase.mp hc).1.symm,hne,
    ha' b (mem_erase.mp hb).2,hb' c (mem_erase.mp hc).2,hf⟩

variable {Y : Configuration} {s : Finset Label}

def step (Y : Configuration) (s : Finset Label) (i j : Label) : Prop :=
  i ∈ s ∧ j ∈ s ∧ Adj Y i j

theorem step_comm {i j : Label} (h : step Y s i j) : step Y s j i :=
  have hj := DrawingCounts.mem_neighbors.mp h.2.2
  ⟨h.2.1,h.1,DrawingCounts.mem_neighbors.mpr ⟨hj.1.symm,
    hj.2.trans_eq (real_inner_comm (Y j) (Y i))⟩⟩

theorem chain_connect {a b c d : Label} (he : s = {a,b,c,d})
    (hab : step Y s a b) (hbc : step Y s b c) (hcd : step Y s c d) :
    ∀ i ∈ s, ∀ j ∈ s, Relation.ReflTransGen (step Y s) i j :=
  have reach (i) (hi : i ∈ s) :
      Relation.ReflTransGen (step Y s) i b ∧ Relation.ReflTransGen (step Y s) b i :=
    have h : i = a ∨ i = b ∨ i = c ∨ i = d := by simpa [he] using hi
    h.elim
      (fun e => e.symm ▸ (show Relation.ReflTransGen (step Y s) a b ∧
        Relation.ReflTransGen (step Y s) b a from ⟨.single hab,.single (step_comm hab)⟩))
      (fun h => h.elim (fun e => by rw [e]; exact ⟨.refl,.refl⟩)
        (fun h => h.elim
          (fun e => by rw [e]; exact ⟨.single (step_comm hbc),.single hbc⟩)
          (fun e => by rw [e]; exact ⟨.head (step_comm hcd) (.single (step_comm hbc)),.tail (.single hbc) hcd⟩)))
  fun i hi j hj => (reach i hi).1.trans (reach j hj).2

theorem connected_by_span (hs : s.card = 4) (f : Label → ℝ)
    (hm : ∀ i ∈ s, |f i| ≤ β)
    (hn : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → β/2 < |f i - f j|)
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Adj Y i j → β < |f i - f j|) :
    ∀ i ∈ s, ∀ j ∈ s, Relation.ReflTransGen (step Y s) i j :=
  have ⟨a,b,c,d,he,ab,bc,cd,h₁,h₂,h₃⟩ := ordered_four s hs f
  have ha : a ∈ s := by simp [he]
  have hb : b ∈ s := by simp [he]
  have hc : c ∈ s := by simp [he]
  have hd : d ∈ s := by simp [he]
  have g₁ := hn a ha b hb ab
  have g₂ := hn b hb c hc bc
  have g₃ := hn c hc d hd cd
  have g₄ := (abs_le.mp (hm a ha)).1
  have g₅ := (abs_le.mp (hm d hd)).2
  have eq₁ := abs_of_nonpos (sub_nonpos.mpr h₁)
  have eq₂ := abs_of_nonpos (sub_nonpos.mpr h₂)
  have eq₃ := abs_of_nonpos (sub_nonpos.mpr h₃)
  chain_connect he
    ⟨ha,hb,Classical.byContradiction fun h => by linarith only [hf a ha b hb ab h,g₂,g₃,g₄,g₅,eq₁,eq₂,eq₃]⟩
    ⟨hb,hc,Classical.byContradiction fun h => by linarith only [hf b hb c hc bc h,g₁,g₃,g₄,g₅,eq₁,eq₂,eq₃]⟩
    ⟨hc,hd,Classical.byContradiction fun h => by linarith only [hf c hc d hd cd h,g₁,g₂,g₄,g₅,eq₁,eq₂,eq₃]⟩

end Thomson18.Drawing.Lens
