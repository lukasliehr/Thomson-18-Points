import T18.FamilyArithmeticWord

/-! Soundness bridge. The lightweight checker verifies all enabled prices
and their common trace-adjusted total without loading real analysis in leaves. -/
noncomputable section
namespace Thomson18.Whole.Factor.FamilyArithmetic.Core
open Queue CAP CAP.Enum
set_option Elab.async false

theorem start_eq (k : ℕ) : start k = Whole.Factor.start k := rfl

theorem signed_eq (w i : ℕ) : signed w i = Whole.Factor.signed w i := rfl

theorem fold_eq (f : ℕ → ℤ) (n : ℕ) : fold f n = Zonal.Lanes.reduce f n := rfl

theorem sum_eq {n : ℕ} [NeZero n] (f : Fin n → ℤ) :
    sum f = Zonal.Lanes.add f := rfl

theorem elt_eq (w : ℕ) (i j : Label) (k : Fin 5) :
    elt w i j k = productTerm w i j k :=
  funext fun r => by simp only [elt, productTerm, start_eq, signed_eq]

theorem z_eq (w : ℕ) (i j : Label) : z w i j = FamilyArithmetic.gram w i j :=
  funext fun k => by simp only [z,fold_eq,elt_eq,start_eq,FamilyArithmetic.gram,rank]

theorem pay_eq (u : ℕ) : pay u = FamilyArithmetic.price u := rfl

theorem total_eq (w u : ℕ) : total w u = aggregate w u := by
  simp only [total, aggregate, z_eq, sum_eq, pay_eq]

theorem request_ok (m : ℕ → ℕ) (w u : ℕ) (i j : Label) (hij : i < j)
    (h : request m w u i j = true) (c : ℕ) (hc : c < 15) (hb : (m (pairNo i j)).testBit c = true) :
    FamilyRows c (products (decode 5 w) i j) (FamilyArithmetic.price u i j) :=
  have hh : wide (z w i j) = true ∧
      allBelow (fun b => if (m (pairNo i j)).testBit b then
        ok b (slot 64 u (pairNo i j)) (pad (z w i j)) else true) 15 = true := by
    simpa only [request, if_pos hij, Bool.and_eq_true_iff] using h
  have he : ok c (slot 64 u (pairNo i j)) (pad (z w i j)) = true := by
    simpa only [if_pos hb] using (allBelow_iff _ _).mp hh.2 c hc
  have hr := all_rows (z := z w i j) (p := slot 64 u (pairNo i j)) hc hh.1 he
  ((z_eq w i j).trans (FamilyArithmetic.gram_eq w i j)) ▸ hr

theorem sound {m : ℕ → ℕ} {w u : ℕ} (h : passed m w u = true) :
    w < capacity 5 ∧ Bounds m w (FamilyArithmetic.price u) :=
  let ⟨hw,h'⟩ := Bool.and_eq_true_iff.mp h
  let ⟨ht,ha⟩ := Bool.and_eq_true_iff.mp h'
  let ht' : Zonal.accept (total w u) :=
    of_decide_eq_true (p := 120084467448*2^42 < total w u / 2^14 * 10^9) ht
  let eq := (total_eq w u).trans (aggregate_eq w u)
  ⟨(Nat.blt_eq.mp hw).trans_eq (show 1 <<< 6048 = capacity 5 by decide +kernel),
    eq ▸ ht',
    fun i j hij => request_ok m w u i j hij (allPairs_sound ha i j)⟩

#print axioms sound
end Thomson18.Whole.Factor.FamilyArithmetic.Core

