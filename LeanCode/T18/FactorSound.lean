import T18.FactorEnergy


/-! Whole-graph degree-six exclusion by exact packed floor comparisons. -/
noncomputable section
namespace Thomson18.FactorReplay
open Queue Ordered.D6 CAP
set_option maxHeartbeats 110000

def vAt (n : ℕ) (i j : Label) (k : Fin 6) : ℕ := slot 40 (G n k) (address i j)

theorem peel_core (p : ℕ → ℕ → ℕ) (t k : ℕ) :
    (frcN t fun s => if Nat.blt s 8 then frcN k (p s) else bad) =
      if t < 8 then p t k else bad := by
  simp only [force, Nat.blt_eq]

theorem peel_aux (a s hints : ℕ) (g : Fin 6 → ℕ) (i j : Label) :
    pair a s hints (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) i j =
      if family a s i j < 8 then
        contribution 224 (columns (family a s i j)) (fun k => slot 40 (g k) (address i j))
          (slot 8 hints (pairNo i j))
      else bad :=
  peel_core (fun t q => contribution 224 (columns t)
    (fun k => slot 40 (g k) q) (slot 8 hints (pairNo i j))) (family a s i j) (address i j)

theorem peel (a s hints n : ℕ) (i j : Label) :
    part a s hints n i j =
      if family a s i j < 8 then
        contribution 224 (columns (family a s i j)) (vAt n i j) (slot 8 hints (pairNo i j))
      else bad :=
  peel_aux a s hints (G n) i j

theorem gram_eq (n : ℕ) (i j : Label) :
    (fun k => weight (vAt n i j) (some k)) = Whole.Factor.products (F n) i j :=
  funext fun k =>
    (congrArg (· - (17179869184:ℤ)) (getG n k i j)).trans (add_sub_cancel_left _ _)

variable {g a s hints n : ℕ}


theorem index_lt (t : Fin 16) (j : J) : 14*t.val+j.val < 224 := by omega

theorem row_bound (k : ℕ) (hk : k < 8) (v : Fin 6 → ℕ) (u : ℕ)
    (hp : contribution 224 (columns k) v u < bad) (t : Fin 16) (j : J) :
    (contribution 224 (columns k) v u : ℤ) - priceOffset ≤
      Zonal.score (fun i => weight v (some i)) ((library k).p t j) ((library k).q t j) :=
  let he := bound_all (columns_ok k hk) hp (index_lt t j)
  by rw [p_link k t j] at he; exact he

theorem rate_spec (i j : Label) (hp : part a s hints n i j < bad) :
    family a s i j < 8 ∧ ∀ t : Fin 16, ∀ z : J, prices a s hints n i j ≤
      Zonal.score (Whole.Factor.products (F n) i j)
        ((library (family a s i j)).p t z) ((library (family a s i j)).q t z) :=
  have ev := peel a s hints n i j
  have hk : family a s i j < 8 := lt_of_not_ge fun he => hp.ne (ev.trans (if_neg (not_lt.mpr he)))
  have hh := ev.trans (if_pos hk)
  ⟨hk,fun t z =>
    let he := row_bound _ hk (vAt n i j) (slot 8 hints (pairNo i j)) (hh.symm.trans_lt hp) t z
    by rw [gram_eq] at he; rw [prices, hh]; exact he⟩


theorem segmentRows (h : matrixOK g a s = true)
    (i j : Label) (hk : family a s i j < 8) (t : Fin 16) :
    Rows (Whole.Factor.knot 6 g i j t.val) (Whole.Factor.knot 6 g i j (t.val+1))
      ((library (family a s i j)).p t) ((library (family a s i j)).q t) :=
  let hrw := rows _ hk t
  by rw [checkpoint h i j hk t.val t.isLt.le,checkpoint h i j hk (t.val+1) t.isLt] at hrw
     exact hrw

theorem pair_table (h : matrixOK g a s = true)
    {X : Configuration} (hx : Admissible X) (hd : Geometric X) (hg : Realizes X g)
    (i j : Label) (hij : i < j) (hp : part a s hints n i j < bad) :
    HasTable (Whole.Factor.products (F n) i j) (prices a s hints n i j) ‖X i-X j‖ :=
  let ⟨hk,hv⟩ := rate_spec i j hp
  let ⟨t,x,y,hx',hy',hs,hr⟩ := Whole.Factor.active_segment hx hd hg 6 i j hij
  have hr' : Whole.Factor.knot 6 g i j t.val*x + Whole.Factor.knot 6 g i j (t.val+1)*y =
      D * ‖X i-X j‖ := hr
  ⟨_,_,⟨segmentTable (segmentRows h i j hk t) hx' hy' hs hr'⟩,hv t⟩

theorem abstract_sound {X : Configuration} (hx : Admissible X)
    (f : Whole.Factor.Blocks 6) (m : Label → Label → ℤ)
    (ha : Zonal.accept (Zonal.total f m))
    (ht : ∀ i j, i < j → HasTable (Whole.Factor.products f i j) (m i j) ‖X i-X j‖) :
    U < energy X :=
  let p := fun i j => if e : i < j then Classical.choose (ht i j e) else 0
  let q := fun i j => if e : i < j then Classical.choose (Classical.choose_spec (ht i j e)) else 0
  have hs : ∀ i j, i < j → Nonempty (Zonal.Table Ordered.D6.degree ‖X i-X j‖ (p i j) (q i j)) ∧
      ∀ k, m i j ≤ Zonal.score (Whole.Factor.products f i j) (p i j k) (q i j k) :=
    fun i j hij => by
      simp only [p,q,dif_pos hij]
      exact Classical.choose_spec (Classical.choose_spec (ht i j hij))
  Zonal.V05 Ordered.D6.degree f m p q hx (fun i j e => Classical.choice (hs i j e).1)
    (fun i j e => (hs i j e).2) ha

theorem sound (h : verify g a s hints n = true) {X : Configuration}
    (hx : Admissible X) (hd : Geometric X) (hg : Realizes X g) : U < energy X :=
  let ⟨hm,hn⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hp,ha⟩ := total_sound hn
  abstract_sound hx (F n) (prices a s hints n) ha fun i j hij => pair_table hm hx hd hg i j hij (hp i j hij)

#print axioms sound
end Thomson18.FactorReplay

