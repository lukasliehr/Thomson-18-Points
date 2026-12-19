import T18.GraphBoundsSymmetry

/-! Reduction to concrete representatives of the five ordered input types. -/
noncomputable section
namespace Thomson18.Crossing.Price
open scoped RealInnerProductSpace
open CAP.Wsos CAP.ThreePoint Finset


def Matches (i j k a b c : Label) : Prop :=
  marked i = marked a ∧ marked j = marked b ∧ marked k = marked c ∧
  kind i j = kind a b ∧ kind i k = kind a c ∧ kind j k = kind b c ∧
  typ i j k = typ a b c

instance (i j k a b c : Label) : Decidable (Matches i j k a b c) := by
  unfold Matches; infer_instance

def Canonical (i j k : Label) : Prop :=
  Matches i j k 0 2 3 ∨ Matches i j k 0 2 4 ∨ Matches i j k 0 1 4 ∨
    Matches i j k 0 4 5 ∨ Matches i j k 4 5 6

instance (i j k : Label) : Decidable (Canonical i j k) := by
  unfold Canonical; infer_instance

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
theorem classify : ∀ i j k : Label, i < j → j < k → Canonical i j k ∨ Canonical k i j :=
  by decide +kernel

variable {i j k a b c : Label}

theorem root_congr (hij : i ≠ j) (hik : i ≠ k) (hab : a ≠ b) (hac : a ≠ c)
    (hi : marked i = marked a) (hx : kind i j = kind a b) (hy : kind i k = kind a c)
    (x y z : ℝ) : kernel i j k x y z = kernel a b c x y z := by
  simp only [kernel,term,row,if_neg hij,if_neg hik,if_neg hab,if_neg hac,hi,hx,hy]

theorem upper_congr (hij : i ≠ j) (hik : i ≠ k) (hab : a ≠ b) (hac : a ≠ c)
    (hi : marked i = marked a) (hx : kind i j = kind a b) (hy : kind i k = kind a c)
    (x y z : ℝ) : upper i j k x y z = upper a b c x y z := by
  simp only [upper,root_congr hij hik hab hac hi hx hy,approximate,weight,hi,hx,hy]

theorem offered_congr (hij : i ≠ j) (hab : a ≠ b) (hi : marked i = marked a)
    (hj : marked j = marked b) (hx : kind i j = kind a b) (ht : typ i j k = typ a b c)
    (x : ℝ) : offered i j k x = offered a b c x := by
  have hy : kind j i = kind b a := (kind_symm j i).trans (hx.trans (kind_symm a b))
  simp only [offered,portion,root_congr hij hij hab hab hi hx hx,
    root_congr hij.symm hij.symm hab.symm hab.symm hj hy hy,zonalAt,Labelled.gram_entry,
    zmat,hi,hj,hx,ht]

theorem matches_test (h : Matches i j k a b c) (hd : Distinct3 i j k) (he : Distinct3 a b c)
    (x y z : ℝ) : test i j k x y z = test a b c x y z :=
  have ⟨hi,hj,hk,hx,hy,hz,ht⟩ := h
  have hx' := (kind_symm j i).trans (hx.trans (kind_symm a b))
  have hy' := (kind_symm k i).trans (hy.trans (kind_symm a c))
  have hz' := (kind_symm k j).trans (hz.trans (kind_symm b c))
  have ht' := (typ23 i k j).trans (ht.trans (typ23 a b c))
  have ht'' := (typ23 j k i).trans ((typ12 j i k).trans
    (ht.trans ((typ12 a b c).trans (typ23 b a c))))
  by rw [test,test,offered_congr hd.1 he.1 hi hj hx ht,offered_congr hd.2.1 he.2.1 hi hk hy ht',
    offered_congr hd.2.2 he.2.2 hj hk hz ht'',
    upper_congr hd.1 hd.2.1 he.1 he.2.1 hi hx hy,
    upper_congr hd.1.symm hd.2.2 he.1.symm he.2.2 hj hx' hz,
    upper_congr hd.2.1.symm hd.2.2.symm he.2.1.symm he.2.2.symm hk hy' hz']

theorem matched (h : Matches i j k a b c) (hd : Distinct3 i j k) (he : Distinct3 a b c)
    (hp : Good a b c) : Good i j k :=
  fun x hx y hy z hz hdet =>
    have ⟨_,_,_,ex,ey,ez,et⟩ := h
    have h' := hp x (ex ▸ hx) y (ey ▸ hy) z (ez ▸ hz) hdet
    by rw [matches_test h hd he, tripleCost,et]; exact h'

structure Representatives : Prop where
  ssd : Good 0 2 3
  sxx : Good 0 2 4
  dxx : Good 0 1 4
  xxy : Good 0 4 5
  yyy : Good 4 5 6

theorem Representatives.ordered (h : Representatives) (hd : Distinct3 i j k)
    (hc : Canonical i j k) : Good i j k := by
  rcases hc with hp|hp|hp|hp|hp
  · exact matched hp hd (by decide) h.ssd
  · exact matched hp hd (by decide) h.sxx
  · exact matched hp hd (by decide) h.dxx
  · exact matched hp hd (by decide) h.xxy
  · exact matched hp hd (by decide) h.yyy

theorem Representatives.sorted (h : Representatives) (hij : i < j) (hjk : j < k) : Good i j k :=
  (classify i j k hij hjk).elim
    (h.ordered ⟨hij.ne,(hij.trans hjk).ne,hjk.ne⟩)
    (fun c => swap23 (swap12 (h.ordered ⟨(hij.trans hjk).ne',hjk.ne',hij.ne⟩ c)))

theorem Representatives.five (h : Representatives) : FiveTests :=
  fun _ _ _ hd => (lt_or_gt_of_ne hd.1).elim
    (fun hij => (lt_or_gt_of_ne hd.2.2).elim (h.sorted hij)
      (fun hkj => (lt_or_gt_of_ne hd.2.1).elim
        (fun hik => swap23 (h.sorted hik hkj))
        (fun hki => swap23 (swap12 (h.sorted hki hij)))))
    (fun hji => (lt_or_gt_of_ne hd.2.1).elim
      (fun hik => swap12 (h.sorted hji hik))
      (fun hki => (lt_or_gt_of_ne hd.2.2).elim
        (fun hjk => swap12 (swap23 (h.sorted hjk hki)))
        (fun hkj => swap12 (swap23 (swap12 (h.sorted hkj hji))))))

#print axioms Representatives.five

end Thomson18.Crossing.Price

