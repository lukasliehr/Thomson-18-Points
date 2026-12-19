import T18.GlobalBoxes
import T18.GraphBoundsLower

/-!
Connect the first packed record to its graph6 adjacency, common counts
and product intervals. The first graph is a triangulation and all its
contacts have exactly two common neighbours.
-/
noncomputable section
namespace Thomson18.Zonal.Lanes.First
open Finset Queue
open scoped RealInnerProductSpace Classical

/-- Graph6 payload, after removing the leading Q and the ASCII bias. -/
def graph : ℕ := 0xf6728b131108c21c40840e201880210079000f8
def adj : ℕ := 0x7c0029e00d0802a300947032840451c10a1871420628c0851838a20214c0c2901c54018b00394003e

def graphTest (i j : Label) : Bool :=
  (adjacent adj i j == edge graph i j) &&
  (if adjacent adj i j then common adj i j == 2 else true) &&
  (if i < j then (box i j).val == (if adjacent adj i j then 0 else common adj i j + 1)
   else true)

theorem graphChecked : allPairs graphTest = true := by decide +kernel

theorem realized {X : Configuration} (hg : Realizes X graph) (i j : Label) :
    adjacent adj i j = true ↔ Contact X i j :=
  let e : adjacent adj i j = edge graph i j :=
    eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (allPairs_sound graphChecked i j)).1).1
  e.symm ▸ hg i j

theorem count_eq {X : Configuration} (hg : Realizes X graph) (i j : Label) :
    common adj i j = (both X i j).card :=
  (common_card adj i j).trans (congrArg Finset.card
    (Finset.filter_congr fun _ _ => and_congr (realized hg _ _) (realized hg _ _)))

theorem edge_two {X : Configuration} (hg : Realizes X graph) {i j : Label}
    (h : Contact X i j) : (both X i j).card = 2 :=
  let hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (allPairs_sound graphChecked i j)).1).2
  by simpa only [(realized hg i j).mpr h, if_true, beq_iff_eq, count_eq hg] using hh

theorem thin_empty {X : Configuration} (hg : Realizes X graph) (i j : Label) :
    thinBoth X i j = ∅ :=
  Finset.eq_empty_of_forall_notMem fun k hk =>
    let h := (Finset.mem_filter.mp hk).2.1
    (show ¬ (2:ℕ) ≤ 1 by decide) ((edge_two hg h.1) ▸ h.2)

theorem box_class {X : Configuration} (hg : Realizes X graph) (i j : Label) (h : i < j) :
    (box i j).val = if Contact X i j then 0 else (both X i j).card + 1 :=
  let hh := (Bool.and_eq_true_iff.mp (allPairs_sound graphChecked i j)).2
  by simpa only [h, if_true, beq_iff_eq, realized hg, count_eq hg] using hh

def productLo (b : Box) : ℝ := ![37/100,-1,-3631/5000,-2991/4360,-8333/12440] b
def productHi (b : Box) : ℝ := ![93/125,-9/50,1/4,9/25,9/25] b

private theorem cutoff (b : Box) :
    0 ≤ (cut b 0:ℝ) ∧ 0 ≤ (cut b 16:ℝ) ∧
    (cut b 0:ℝ)^2 ≤ (Zonal.Basis.grid:ℝ)^2*(2-2*productHi b) ∧
    (Zonal.Basis.grid:ℝ)^2*(2-2*productLo b) ≤ (cut b 16:ℝ)^2 := by
  fin_cases b <;> norm_num [cut, lo, hi, Zonal.Basis.grid, productLo, productHi]

theorem covered_product {X : Configuration} (hx : Admissible X) {b : Box} {i j : Label}
    (hl : productLo b ≤ ⟪X i, X j⟫) (hu : ⟪X i, X j⟫ ≤ productHi b) :
    inBox b ‖X i-X j‖ :=
  let d := ‖X i-X j‖
  let q : ℝ := Zonal.Basis.grid
  let e : (q*d)^2 = q^2 * (2-2*⟪X i,X j⟫) := by
    simp only [d, mul_pow, norm_sub_sq_real, hx.2]
    ring
  let hn : 0 ≤ q*d := mul_nonneg (by norm_num [q,Zonal.Basis.grid]) (norm_nonneg _)
  let ⟨h1,h2,h3,h4⟩ := cutoff b
  let m₁ : (cut b 0:ℝ)^2 ≤ (q*d)^2 :=
    h3.trans ((mul_le_mul_of_nonneg_left (by linarith only [hu]) (sq_nonneg q)).trans_eq e.symm)
  let m₂ : (q*d)^2 ≤ (cut b 16:ℝ)^2 :=
    e.trans_le ((mul_le_mul_of_nonneg_left (by linarith only [hl]) (sq_nonneg q)).trans h4)
  ⟨by nlinarith only [m₁,hn,h1], by nlinarith only [m₂,hn,h2]⟩

private theorem nonedge (b : Box) (t : ℝ) (hl : -1 ≤ t) (hu : t < 35/100) :
    ∀ c : ℕ, b.val = c+1 →
    (2*(c:ℝ)*(37/100))^2 ≤ (1+2*t+1) * (c*(1+((c:ℝ)-1)*(744/1000))) →
    (c = 0 → t < -18/100 ∨ 60/100 < t) →
    (c = 1 → t < 25/100 ∨ 45/100 < t) →
    productLo b ≤ t ∧ t ≤ productHi b
  | 0,h,_,h0,_ =>
    let hb : b = 1 := Fin.ext h
    hb.symm ▸ (show productLo 1 ≤ t ∧ t ≤ productHi 1 from
      ⟨hl, by norm_num [productHi]; rcases h0 rfl with hh | hh <;> linarith⟩)
  | 1,h,hc,_,h1 =>
    let hb : b = 2 := Fin.ext h
    hb.symm ▸ (show -3631/5000 ≤ t ∧ t ≤ 1/4 from
      ⟨by norm_num at hc; linarith only [hc],
        by rcases h1 rfl with hh | hh <;> linarith only [hh,hu]⟩)
  | 2,h,hc,_,_ =>
    let hb : b = 3 := Fin.ext h
    hb.symm ▸ (show -2991/4360 ≤ t ∧ t ≤ 9/25 from
      ⟨by norm_num at hc; linarith only [hc], by linarith only [hu]⟩)
  | 3,h,hc,_,_ =>
    let hb : b = 4 := Fin.ext h
    hb.symm ▸ (show -8333/12440 ≤ t ∧ t ≤ 9/25 from
      ⟨by norm_num at hc; linarith only [hc], by linarith only [hu]⟩)
  | _+4,h,_,_,_ => by omega

theorem product_bounds {X : Configuration} (hx : Admissible X) (hb : Geometric X)
    (hg : Realizes X graph) (i j : Label) (h : i < j) :
    productLo (box i j) ≤ ⟪X i,X j⟫ ∧ ⟪X i,X j⟫ ≤ productHi (box i j) :=
  let he := box_class hg i j h
  if hc : Contact X i j then
    let h0 : box i j = 0 := Fin.ext (he.trans (if_pos hc))
    let u := hb.cap i j h.ne
    h0.symm ▸ (show productLo 0 ≤ ⟪X i,X j⟫ ∧ ⟪X i,X j⟫ ≤ productHi 0 from
      ⟨hc.2,by norm_num [productHi]; linarith only [u]⟩)
  else
    let hl : |⟪X i,X j⟫| ≤ 1 := by
      simpa only [hx.2, one_mul] using abs_real_inner_le_norm (X i) (X j)
    let hu : ⟪X i,X j⟫ < 35/100 := lt_of_not_ge fun hr => by
      simpa [thin_empty hg] using hb.high i j h.ne hc hr
    nonedge _ _ (abs_le.mp hl).1 hu _ (he.trans (if_neg hc)) (common_cs hx hb.cap i j)
      (hb.zero i j h.ne) (hb.one i j h.ne)

/-- An admissible competitor realizing the given contact graph and satisfying
the established geometric box rules has energy strictly above U. -/
theorem first_whole {X : Configuration} (hx : Admissible X)
    (hb : Geometric X) (hg : Realizes X graph) : U < energy X :=
  whole_chord hx fun i j h =>
    let h' := product_bounds hx hb hg i j h
    covered_product hx h'.1 h'.2

#print axioms first_whole

