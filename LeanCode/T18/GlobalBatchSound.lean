import T18.GlobalGraph
import T18.GlobalBatchKernel

/-! Soundness of the batch checker. A fourth common neighbour can only
raise the lower endpoint. Its wider enclosing interval is therefore safe. -/
noncomputable section
namespace Thomson18.Zonal.Lanes.Batch
open Finset Queue First
open scoped RealInnerProductSpace Classical
namespace Rec
variable {r : Rec} (h : r.ok = true) {X : Configuration} (hg : Realizes X r.graph)

include h hg in
theorem contact_iff (i j : Label) : adjacent r.adj i j = true ↔ Contact X i j :=
  let e : adjacent r.adj i j = edge r.graph i j :=
    eq_of_beq (Bool.and_eq_true_iff.mp (r.graph_checked h i j)).1
  e.symm ▸ hg i j

include h hg in
theorem count_spec (i j : Label) : common r.adj i j = (both X i j).card :=
  (common_card r.adj i j).trans (congrArg Finset.card
    (Finset.filter_congr fun _ _ => and_congr (contact_iff h hg _ _) (contact_iff h hg _ _)))

include h hg in
theorem two {i j : Label} (hc : Contact X i j) : (both X i j).card = 2 :=
  let hh := (Bool.and_eq_true_iff.mp (r.graph_checked h i j)).2
  by simpa only [(contact_iff h hg i j).mpr hc, if_true, beq_iff_eq, count_spec h hg] using hh

include h hg in
theorem four {i j : Label} (hne : i ≠ j) (hc : ¬ Contact X i j) : (both X i j).card ≤ 4 :=
  let hh := (Bool.and_eq_true_iff.mp (r.graph_checked h i j)).2
  by simpa only [contact_iff h hg, if_neg hc, if_neg hne, count_spec h hg, Nat.ble_eq] using hh

include h hg in
theorem empty (i j : Label) : thinBoth X i j = ∅ :=
  Finset.eq_empty_of_forall_notMem fun k hk =>
    let hs := (Finset.mem_filter.mp hk).2.1
    (show ¬ (2:ℕ) ≤ 1 by decide) ((two h hg hs.1) ▸ hs.2)
private theorem nonedge (b : Box) (t : ℝ) (hl : -1 ≤ t) (hu : t < 35/100) :
    ∀ c : ℕ, c ≤ 4 → b.val = min 3 c+1 →
    (2*(c:ℝ)*(37/100))^2 ≤ (1+2*t+1) * (c*(1+((c:ℝ)-1)*(744/1000))) →
    (c = 0 → t < -18/100 ∨ 60/100 < t) →
    (c = 1 → t < 25/100 ∨ 45/100 < t) →
    productLo b ≤ t ∧ t ≤ productHi b
  | 0,_,h,_,h0,_ =>
    let hb : b = 1 := Fin.ext h
    hb.symm ▸ (show productLo 1 ≤ t ∧ t ≤ productHi 1 from
      ⟨hl, by norm_num [productHi]; rcases h0 rfl with hh | hh <;> linarith⟩)
  | 1,_,h,hc,_,h1 =>
    let hb : b = 2 := Fin.ext h
    hb.symm ▸ (show -3631/5000 ≤ t ∧ t ≤ 1/4 from
      ⟨by norm_num at hc; linarith only [hc],
        by rcases h1 rfl with hh | hh <;> linarith only [hh,hu]⟩)
  | 2,_,h,hc,_,_ =>
    let hb : b = 3 := Fin.ext h
    hb.symm ▸ (show -2991/4360 ≤ t ∧ t ≤ 9/25 from
      ⟨by norm_num at hc; linarith only [hc], by linarith only [hu]⟩)
  | 3,_,h,hc,_,_ =>
    let hb : b = 4 := Fin.ext h
    hb.symm ▸ (show -8333/12440 ≤ t ∧ t ≤ 9/25 from
      ⟨by norm_num at hc; linarith only [hc], by linarith only [hu]⟩)
  | 4,_,h,hc,_,_ =>
    let hb : b = 4 := Fin.ext h
    hb.symm ▸ (show -8333/12440 ≤ t ∧ t ≤ 9/25 from
      ⟨by norm_num at hc; linarith only [hc], by linarith only [hu]⟩)
  | _+5,h,_,_,_,_ => by omega


include h hg in
theorem estimates (hx : Admissible X) (hb : Geometric X) (i j : Label) (hij : i < j) :
    productLo (r.box i j) ≤ ⟪X i,X j⟫ ∧ ⟪X i,X j⟫ ≤ productHi (r.box i j) :=
  if hc : Contact X i j then
    let h0 : r.box i j = 0 := if_pos ((contact_iff h hg i j).mpr hc)
    let u := hb.cap i j hij.ne
    h0.symm ▸ (show productLo 0 ≤ ⟪X i,X j⟫ ∧ ⟪X i,X j⟫ ≤ productHi 0 from
      ⟨hc.2,by norm_num [productHi]; linarith only [u]⟩)
  else
    let hl : |⟪X i,X j⟫| ≤ 1 := by
      simpa only [hx.2, one_mul] using abs_real_inner_le_norm (X i) (X j)
    let hu : ⟪X i,X j⟫ < 35/100 := lt_of_not_ge fun hr => by
      simpa [empty h hg] using hb.high i j hij.ne hc hr
    let he : (r.box i j).val = min 3 (both X i j).card + 1 := by
      simp only [box, contact_iff h hg, if_neg hc, count_spec h hg, idx, Nat.mod_eq_of_lt
        (show min 3 (both X i j).card + 1 < 5 by omega)]
    nonedge _ _ (abs_le.mp hl).1 hu _ (four h hg hij.ne hc) he (common_cs hx hb.cap i j)
      (hb.zero i j hij.ne) (hb.one i j hij.ne)

include h hg in
theorem exclude (hx : Admissible X) (hb : Geometric X) : U < energy X :=
  let hd (i j : Label) (hij : i < j) : inBox (r.box i j) ‖X i-X j‖ :=
    let hs := estimates h hg hx hb i j hij
    covered_product hx hs.1 hs.2
  let seg := fun i j => if hij : i < j then Classical.choose (covered (hd i j hij)) else 0
  let tab (i j : Label) (hij : i < j) :
      Table degree ‖X i-X j‖ (p' (r.box i j) (seg i j)) (q' (r.box i j) (seg i j)) := by
    simpa only [seg,dif_pos hij] using Classical.choice (Classical.choose_spec (covered (hd i j hij)))
  V05 degree r.F r.m (fun i j => p' (r.box i j) (seg i j))
    (fun i j => q' (r.box i j) (seg i j)) hx tab
    (fun i j hij k => r.row_checked h i j hij (row (seg i j) k)) (r.accepted h)

