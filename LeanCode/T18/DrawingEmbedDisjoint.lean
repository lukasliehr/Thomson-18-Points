import T18.DrawingEmbedSigns

/- The rotation and fan arguments are adapted from the 17-site project,
   modules DrawFace, DrawRay, DrawFan. -/

noncomputable section
open Thomson18.Drawing
namespace Thomson18.Draw.Seed
variable {Y : Configuration} (s : Seed Y) {i j k l : L}

theorem orient_pos (i j k : L) :
    s.orient i j k = true ↔ 0 < vol (s.Z i) (s.Z j) (s.Z k) := pos_yes

theorem no_three (h : Three Y i j k l)
    (h₁ : s.orient i j k) (h₂ : s.orient i j l) (h₃ : s.orient i l k)
    (h₄ : s.orient l j k) : False := by
  have he := volume_relation (s.Z i) (s.Z l) (s.Z j) (s.Z k)
  rw [vol_cycle (s.Z k), vol_cycle (s.Z j),vol_swap (s.Z i) (s.Z l) (s.Z j)] at he
  exact
    have a := (s.orient_pos _ _ _).mp h₁
    have b := (s.orient_pos _ _ _).mp h₂
    have c := (s.orient_pos _ _ _).mp h₃
    have d := (s.orient_pos _ _ _).mp h₄
    s.three _ _ _ _ h _ _ _ _ d.le c.le b.le a.le (by positivity)
      (by rw [smul_neg,← sub_eq_add_neg,sub_eq_zero,sub_eq_iff_eq_add.mp he]; module)

theorem no_four (h : Two Y i j k l) :
    ¬(s.orient i k l ≠ s.orient j k l ∧
        s.orient i k l = s.orient l i j ∧ s.orient j k l = s.orient k i j) := by
  intro e
  have hr := s.triple i k l h.2.2.1 h.2.2.2.1 (adj_ne h.2.1)
  exact
    let ⟨hij,hkl,hik,hil,hjk,hjl⟩ := h
    have ht := s.triple j k l hjk hjl (adj_ne hkl)
    have hv := volume_relation (s.Z i) (s.Z j) (s.Z k) (s.Z l)
    have hn {a b c : L} (h : ¬s.orient a b c) : vol (s.Z a) (s.Z b) (s.Z c) ≤ 0 :=
      not_lt.mp (fun v => h ((s.orient_pos _ _ _).mpr v))
    if h₁ : s.orient i k l then
      have h₂ : ¬s.orient j k l := fun u => e.1 (h₁.trans u.symm)
      have hs := (s.orient_pos _ _ _).mp h₁
      have hY := (s.orient_pos _ _ _).mp (e.2.1.symm.trans h₁)
      have hX := hn (a := k) (b := i) (c := j) (fun v => h₂ (e.2.2.trans v))
      s.two _ _ _ _ h _ _ _ _ (neg_nonneg.mpr (hn h₂)) hs.le hY.le (neg_nonneg.mpr hX)
        (by linarith [hn h₂]) (by rw [sub_eq_iff_eq_add.mp hv]; module)
    else
      have h₂ : s.orient j k l := by cases q : s.orient j k l <;> grind
      have hs := (s.orient_pos _ _ _).mp h₂
      have hX := (s.orient_pos _ _ _).mp (e.2.2.symm.trans h₂)
      have hY := hn (a := l) (b := i) (c := j) (fun v => h₁ (e.2.1.trans v))
      s.two _ _ _ _ h _ _ _ _ hs.le (neg_nonneg.mpr (hn h₁)) (neg_nonneg.mpr hY) hX.le
        (by linarith [hn h₁]) (by rw [show -vol (s.Z i) (s.Z k) (s.Z l) • s.Z j = _ from neg_smul _ _, sub_eq_iff_eq_add.mp hv]; module)

theorem gap_excludes (hij : Adj Y i j) (hik : Adj Y i k) (hjk : Adj Y j k)
    (hil : Adj Y i l) (hjl : j ≠ l) (hkl : k ≠ l) (h₁ : s.orient i j k)
    (h₂ : s.orient i j l) (h₃ : s.orient i l k) : False := by
  by_cases h₄ : s.orient l j k
  · exact s.no_three ⟨hij,hik,hjk,adj_ne hil,hjl,hkl⟩ h₁ h₂ h₃ h₄
  · exact s.no_four ⟨hil,hjk,adj_ne hij,adj_ne hik,hjl.symm,hkl.symm⟩
      ⟨fun e => h₄ (e.symm.trans h₁), h₁.trans
        (h₃.symm.trans (s.rotate k i l).symm), by
          rw [s.rotate j i l,s.orient_swap (adj_ne hij) (adj_ne hil) hjl,h₂]
          exact Bool.eq_false_iff.mpr h₄⟩

end Thomson18.Draw.Seed

end

noncomputable section
open Thomson18.Drawing
namespace Thomson18.Draw.Seed
variable {Y : Configuration} (s : Seed Y) {i j k : L}

def predecessor (i : L) : Equiv.Perm (Ray Y i) :=
  (s.index i).trans ((predPerm _).trans (s.index i).symm)

theorem index_pred (a : Ray Y i) : s.index i (s.predecessor i a) = prv (s.index i a) := by
  simp [predecessor,predPerm]

theorem iterate_pred (a b : Ray Y i) : ∃ n : ℕ, (⇑(s.predecessor i))^[n] a = b := by
  obtain ⟨n,hn⟩ := meet_all (s.index i a) (s.index i b)
  exact
    have h : Function.Semiconj (s.index i) (⇑(s.predecessor i)) prv := fun a => s.index_pred a
    ⟨n,(s.index i).injective (((h.iterate_right n) a).trans hn)⟩

def follow (i j : L) (h : Adj Y i j) : L := s.predecessor i ⟨j,h⟩

theorem follow_adj (h : Adj Y i j) : Adj Y i (s.follow i j h) :=
  (s.predecessor i ⟨j,h⟩).property

theorem inside {a b : Ray Y i} (ha : a ≠ b)
    (hne : s.predecessor i b ≠ a) (h₁ : s.orient i a b) :
    s.orient i a (s.predecessor i b) ∧ s.orient i (s.predecessor i b) b := by
  have he := between (s.index i a) (s.index i b) ((s.index i).injective.ne ha)
    (by rw [← s.index_pred]; exact (s.index i).injective.ne hne)
  simp only [← s.index_pred,s.index_lt] at he
  exact
    have hnb : (s.predecessor i b).val ≠ b.val :=
      fun hab => by
        simp only [hab,s.prior_self,Bool.false_eq_true,false_and,and_false,false_or] at he
        exact (s.flip ha.symm).mp he.1 he.2
    (s.position (adj_ne a.property) (adj_ne (s.predecessor i b).property)
      (adj_ne b.property) (fun e => hne (Subtype.ext e.symm))
      (fun e => ha (Subtype.ext e)) hnb).2 h₁ he


theorem consecutive (hij : Adj Y i j) (hik : Adj Y i k) (hjk : Adj Y j k)
    (h₁ : s.orient i j k) : s.follow i k hik = j := by
  by_contra h₀
  exact
    have hne : s.predecessor i ⟨k,hik⟩ ≠ (⟨j,hij⟩ : Ray Y i) :=
      fun e => h₀ (congrArg Subtype.val e)
    have hab := s.inside (a := ⟨j,hij⟩) (b := ⟨k,hik⟩)
      (fun e => adj_ne hjk (congrArg Subtype.val e)) hne h₁
    have hnk : k ≠ s.follow i k hik :=
      fun e => by
        have hb : s.orient i (s.follow i k hik) k := hab.2
        have hc := vol_swap (s.Z i) (s.Z k) (s.Z k)
        rw [←e,orient_pos] at hb
        linarith
    s.gap_excludes hij hik hjk (s.follow_adj hik) (Ne.symm h₀) hnk h₁ hab.1 hab.2

theorem order_jump {j k : L} (hij : Adj Y i j) (hik : Adj Y i k) :
    tick (s.prior i (s.follow i j hij) k) - tick (s.prior i j k) =
      (if j=k then (1:ℤ) else 0) -
      (if (s.index i ⟨j,hij⟩).val = 0 then (1:ℤ) else 0) := by
  have h := turn_delta (s.index i ⟨j,hij⟩) (s.index i ⟨k,hik⟩)
  simpa only [← s.index_pred, s.index_lt, Equiv.apply_eq_iff_eq, show (⟨j,hij⟩ : Ray Y i) = ⟨k,hik⟩ ↔ j=k from Subtype.ext_iff,
    follow, tick] using! h

end Thomson18.Draw.Seed

end

/-! The value in the sector immediately after a ray. A jump is the
contribution of exactly one oriented edge. -/
open Thomson18.Drawing Thomson18.DrawingCounts
open scoped Classical
noncomputable section
namespace Thomson18.Draw.Seed

variable {Y : Configuration} (s : Seed Y) {i j k l : L}

def left (i j k l : L) : ℤ :=
  if i=k then tick (s.side i l) - tick (s.prior i j l)
  else if i=l then -(tick (s.side i k) - tick (s.prior i j k))
  else cone (s.side k l) (s.side i l) (s.side k i) (s.orient i k l)

def moveSpoke (i j k : L) : ℤ :=
  spoke (s.side i j) (s.side i k) (s.side j k) (s.orient k i j)

def stepCost (i j : L) : ℤ :=
  if h : Adj Y i j then (if (s.index i ⟨j,h⟩).val = 0 then 1 else 0) else 0

def flow (i j k : L) : ℤ :=
  if k = i then 0 else if k = j then s.stepCost j i else -s.moveSpoke i j k

theorem left_reverse (hkl : k ≠ l) (i j : L) :
    s.left i j k l = -s.left i j l k := by
  by_cases hik : i = k
  · subst i
    simp [left,hkl]
  · by_cases hil : i = l
    · subst i
      simp [left,hkl.symm]
    · simp only [left,if_neg hik,if_neg hil,s.side_swap hkl,
        s.side_swap hil,s.side_swap hik,s.orient_swap hik hil hkl]
      simpa only [Bool.not_not,neg_neg] using
        (congrArg Neg.neg (cone_reverse (s.side k l) (s.side i l) (!(s.side i k))
          (s.orient i k l))).symm

theorem left_self (_hij : i ≠ j) : s.left i j i j = tick (s.side i j) := by
  simp [left,s.prior_self,tick]

theorem left_jump (hij : i ≠ j) :
    s.left i j i j - s.left j i i j = 1 := by
  rw [s.left_self hij,s.left_reverse hij,s.left_self hij.symm,s.side_swap hij]
  cases s.side i j <;> decide

theorem step_off (hij : Adj Y i j) (hjk : j ≠ k) (hjl : j ≠ l) :
    s.left j (s.follow j i (back hij)) k l = s.left j i k l := by
  simp [left,hjk,hjl]

theorem step_on (hij : Adj Y i j) (hjl : Adj Y j l) :
    s.left j (s.follow j i (back hij)) j l - s.left j i j l =
      s.stepCost j i - (if i=l then 1 else 0) := by
  simp only [left, if_true, stepCost,dif_pos (back hij)]
  linarith only [s.order_jump (back hij) hjl]

theorem edge_flow (hij : Adj Y i j) (hkl : Adj Y k l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    s.left j i k l - s.left i j k l = s.flow i j k - s.flow i j l := by
  have h := guard_winding apex (s.Z i) (s.Z j) (s.Z k) (s.Z l)
    (s.pair _ _ (adj_ne hkl)) (s.pair _ _ (adj_ne hij)) (s.pair _ _ hil)
    (s.pair _ _ hik.symm) (s.pair _ _ hjl) (s.pair _ _ hjk.symm)
    (s.triple _ _ _ hik hil (adj_ne hkl)) (s.triple _ _ _ hjk hjl (adj_ne hkl))
    (s.triple _ _ _ hik.symm hjk.symm (adj_ne hij))
    (s.triple _ _ _ hil.symm hjl.symm (adj_ne hij))
    (s.no_four ⟨hij,hkl,hik,hil,hjk,hjl⟩)
  simp only [left,if_neg hjk,if_neg hjl,if_neg hik,if_neg hil,flow,if_neg hik.symm,
    if_neg hjk.symm,if_neg hil.symm,if_neg hjl.symm,moveSpoke]
  rw [s.side_swap hik.symm,s.side_swap hjk.symm]
  exact (show ∀ a b c d : ℤ, a-b=c-d → b-a = -c - -d from
    fun a b c d e => by linarith) _ _ _ _ h

theorem at_start (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    s.left j i i l - s.left i j i l = s.moveSpoke i j l := by
  have h := incident (s.side i j) (s.side i l) (s.side j l) (s.orient i j l)
  simp only [left,if_neg hij.symm,if_neg hjl,if_true,moveSpoke,
    s.rotate l i j, s.rotate j i l,s.orient_swap hij hil hjl]
  exact (show ∀ a b c : ℤ, a-b = 0-c → b-a = c from fun a b c e => by linarith) _ _ _ h

theorem spoke_swap (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    s.moveSpoke j i l = -s.moveSpoke i j l := by
  rw [moveSpoke,moveSpoke,s.side_swap hij,s.orient_swap hil.symm hjl.symm hij]
  exact spoke_reverse _ _ _ _

theorem starts (hij : Adj Y i j) (hil : Adj Y i l) :
    s.left j (s.follow j i (back hij)) i l - s.left i j i l = s.flow i j i - s.flow i j l := by
  by_cases h : j=l
  · subst l
    rw [s.left_reverse (adj_ne hij),s.left_reverse (adj_ne hij) i j]
    simp only [flow,if_true,if_neg (adj_ne hij).symm]
    exact
      have hco := s.step_on hij (back hij)
      have hj := s.left_jump (adj_ne hij).symm
      by rw [if_pos rfl] at hco; linarith only [hco,hj]
  · simp only [s.step_off hij (adj_ne hij).symm h,flow,if_true,if_neg (adj_ne hil).symm,if_neg (Ne.symm h)]
    simpa using s.at_start (adj_ne hij) (adj_ne hil) h

theorem ends (hij : Adj Y i j) (hjl : Adj Y j l) (hil : i ≠ l) :
    s.left j (s.follow j i (back hij)) j l - s.left i j j l = s.flow i j j - s.flow i j l := by
  have h := s.at_start (adj_ne hij).symm (adj_ne hjl) hil
  rw [s.spoke_swap (adj_ne hij) hil (adj_ne hjl)] at h
  have hj := s.step_on hij hjl
  simp only [flow,if_neg (adj_ne hij).symm,if_true,if_neg hil.symm,if_neg (adj_ne hjl).symm,
    if_neg hil] at hj ⊢
  linarith only [hj,h]

theorem flow_rule (hij : Adj Y i j) (hkl : Adj Y k l) :
    s.left j (s.follow j i (back hij)) k l - s.left i j k l =
      s.flow i j k - s.flow i j l := by
  by_cases h : i = k
  · subst k
    exact s.starts hij hkl
  · by_cases h' : i = l
    · subst l
      rw [s.left_reverse (adj_ne hkl),s.left_reverse (adj_ne hkl) i j]
      linarith only [s.starts hij (back hkl)]
    · by_cases h₁ : j=k
      · subst k
        exact s.ends hij hkl h'
      · by_cases h₂ : j=l
        · subst l
          rw [s.left_reverse (adj_ne hkl),s.left_reverse (adj_ne hkl) i j]
          linarith only [s.ends hij (back hkl) h]
        · rw [s.step_off hij h₁ h₂, s.edge_flow hij hkl h h' h₁ h₂]


def toll (i j k : L) : ℤ := if k=i ∨ k=j then 0 else s.moveSpoke i j k
def unitEdge (i j k l : L) : ℤ :=
  (if i=k ∧ j=l then 1 else 0) - (if i=l ∧ j=k then 1 else 0)

theorem jump_start (hij : Adj Y i j) (hil : Adj Y i l) :
    s.left i j i l - s.left j i i l =
    s.toll i j i - s.toll i j l + unitEdge i j i l := by
  by_cases hj : j=l
  · subst l
    simpa [toll,unitEdge,adj_ne hij] using s.left_jump (adj_ne hij)
  · simp [toll,unitEdge,adj_ne hil,(adj_ne hil).symm,hj,Ne.symm hj]
    linarith only [s.at_start (adj_ne hij) (adj_ne hil) hj]

theorem jump_end (hij : Adj Y i j) (hjl : Adj Y j l) (hil : i ≠ l) :
    s.left i j j l - s.left j i j l =
    s.toll i j j - s.toll i j l + unitEdge i j j l := by
  have h := s.at_start (adj_ne hij).symm (adj_ne hjl) hil
  simpa [s.spoke_swap (adj_ne hij) hil (adj_ne hjl),toll,unitEdge,adj_ne hij,
    (adj_ne hjl).symm,hil,hil.symm] using h

theorem unit_swap (i j k l : L) : unitEdge i j k l = -unitEdge i j l k := by
  unfold unitEdge
  rw [neg_sub]

theorem jump_edge (hij : Adj Y i j) (hkl : Adj Y k l) :
    s.left i j k l - s.left j i k l =
    s.toll i j k - s.toll i j l + unitEdge i j k l := by
  by_cases h : i=k
  · subst k
    exact s.jump_start hij hkl
  · by_cases h' : i=l
    · subst l
      rw [s.left_reverse (adj_ne hkl),s.left_reverse (adj_ne hkl) j i,unit_swap i j k i]
      linarith only [s.jump_start hij (back hkl)]
    · by_cases h₁ : j=k
      · subst k
        exact s.jump_end hij hkl h'
      · by_cases h₂ : j=l
        · subst l
          rw [s.left_reverse (adj_ne hkl),s.left_reverse (adj_ne hkl) j i,unit_swap i j k j]
          linarith only [s.jump_end hij (back hkl) h]
        · have he := s.edge_flow hij hkl h h' h₁ h₂
          simp [unitEdge,flow,toll,h,h',h₁,h₂,Ne.symm h,Ne.symm h',Ne.symm h₁,Ne.symm h₂] at he ⊢
          linarith only [he]

end Thomson18.Draw.Seed

end
