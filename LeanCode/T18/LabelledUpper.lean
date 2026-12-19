import T18.LabelledPairSound

/-! A symmetric pair sheet needs only one chord polynomial per
unordered pair. Verify the symmetry of the actual shares and loss
entries before transporting a witness to the other orientation. -/

noncomputable section
namespace Thomson18.Labelled.K.Claims
open Queue MvPolynomial

def balanced (s : Claims) := allPairs fun i j =>
  (s.L.loss i.val j.val == s.L.loss j.val i.val) &&
  allV fun k => s.raw.shareRow i j k == s.raw.shareRow j i k

def upperRow (s : Claims) (i : Label) :=
  allV fun j => if Nat.blt i.val j.val then
    (s.minor i j).test (s.L.edge (min i j) (max i j)).1 (s.L.loss i.val j.val)
      (s.raw.pLhs s.L s.w s.pen i j)
  else true

def Upper (s : Claims) : Prop := ∀ i, s.upperRow i = true

theorem share_symm {s : Claims} (h : s.balanced = true) (i j k : Label) :
    (s.raw.data s.w).share j i k = (s.raw.data s.w).share i j k :=
  have hs : s.raw.shareRow i j k = s.raw.shareRow j i k :=
    eq_of_beq (allV_sound (Bool.and_eq_true_iff.mp (allPairs_sound h i j)).2 k)
  show s.raw.shareU s.w j i k = s.raw.shareU s.w i j k from
    by simp only [Raw.shareU,ee_comm s.w i j,hs]

theorem loss_symm {s : Claims} (h : s.balanced = true) (i j : Label) :
    s.L.loss i.val j.val = s.L.loss j.val i.val :=
  eq_of_beq (Bool.and_eq_true_iff.mp (allPairs_sound h i j)).1

theorem extra_symm (p : Bool) (i j : Label) : extraU p j i = extraU p i j :=
  by cases p <;> simp only [extraU,if_true,Bool.false_eq_true,if_false,penaltyExtra,
    plainExtra,Centers.tau_symm j i]

theorem zonal_symm (D : Data) (i j : Label) (t : RP) :
    D.zonalPoly j i t = D.zonalPoly i j t :=
  have h : ∀ l, D.Z l j i = D.Z l i j := fun l => by simpa using (D.psd l).isHermitian.apply i j
  by simp only [Data.zonalPoly,h]

theorem pair_symm {s : Claims} (h : s.balanced = true) (i j : Label) (t : RP) :
    (s.raw.data s.w).pairPoly (extraU s.pen) j i t =
      (s.raw.data s.w).pairPoly (extraU s.pen) i j t :=
  have hp (k : Label) : (j ≠ k ∧ i ≠ k) ↔ (i ≠ k ∧ j ≠ k) := and_comm
  by
    simp only [Data.pairPoly,share_symm h i j,hp,extra_symm s.pen i j,zonal_symm _ i j]
    ring

theorem reverse (s : Claims) (hb : s.balanced = true)
    {i j : Vertex} :
    (s.raw.pLhs s.L s.w s.pen j i).poly = (s.raw.pLhs s.L s.w s.pen i j).poly := by
  simp only [Raw.pLhs,Raw.poly_pairLine,min_comm j i,max_comm j i,pair_symm hb i j]

theorem row_sound {s : Claims} (ha : s.Upper) (hb : s.balanced = true)
    (h : s.L.chordCheck s.w = true) {i j : Vertex} (hij : i ≠ j) :
    (s.raw.pLhs s.L s.w s.pen i j).poly = (s.minor i j).witness.expand 0 ∧
    10^30 * loss (s.minor i j).witness.tail.floor
      ((s.L.edge (min i j) (max i j)).1 / (2:ℝ)^60) ≤ (s.L.loss i.val j.val : ℝ) :=
  have ht (a b : Vertex) (hab : a < b) :
      (s.minor a b).test (s.L.edge (min a b) (max a b)).1 (s.L.loss a.val b.val)
        (s.raw.pLhs s.L s.w s.pen a b) = true :=
    have hh := Nat.blt_eq.mpr (show a.val < b.val from hab)
    by simpa only [if_pos hh] using allV_sound (ha a) b
  (lt_or_gt_of_ne hij).elim
    (fun hlt => Minor.sound (ht i j hlt) (Ledger.entry h (Ledger.min_lt_max hij)).2.1)
    (fun hgt =>
      have hh := Minor.sound (ht j i hgt) (Ledger.entry h (Ledger.min_lt_max hij.symm)).2.1
      by simpa only [s.reverse (i := i) (j := j) hb,minor,min_comm j i,max_comm j i,loss_symm hb j i] using hh)

theorem upper_complete (s : Claims) {b : ℕ} (hv : s.L.valid s.w b = true)
    (ht : s.raw.ForAll s.w s.L) (hc : s.costOK = true) (hb : s.balanced = true) (ha : s.Upper) :
    Ledger.Realized hv (extraU s.pen) :=
  let h := (Bool.and_eq_true_iff.mp hv).1
  let ⟨T, hT⟩ := Raw.witnesses h ht
  let forms : Ledger.Forms := ⟨s.raw.data s.w, s.pair,T⟩
  let S := Ledger.sheet h forms
  have hp (i j : Vertex) (hij : i ≠ j) :
      S.PairCheck (extraU s.pen) i j ∧ 10^30 * S.ε i j ≤ s.L.rawLoss i j :=
    have hh := row_sound ha hb h hij
    have hd := (Raw.chord_ne h hij).1
    ⟨(s.raw.poly_pLhs h s.pen hij).symm.trans hh.1,
      by simpa only [Sheet.ε,S,forms,Ledger.sheet,hd,pair,Ledger.rawLoss] using hh.2⟩
  ⟨forms, fun i j hij => (hp i j hij).1,(hT s.pair).1,(hT s.pair).2,
    fun i j hij => (hp i j hij).2,roots hc,labels hc⟩

end Thomson18.Labelled.K.Claims
