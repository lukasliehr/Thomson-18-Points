import T18.HistogramContactCore

/-! Symmetry of the all-contact expression reduces the initial eight
octants to the four compatible with increasing normalized products.
The boundary at one half belongs to side zero in each coordinate. -/
noncomputable section
namespace Thomson18.Histogram.Contacts
open CAP.Bernstein Crossing Crossing.Bern

def side (a b : ℝ) : ℕ := if a ≤ b then 0 else 1

structure Failure (X : ℕ) (u v : ℕ → ℝ) : Prop where
  hu : ∀ j, 0 ≤ u j
  hv : ∀ j, 0 ≤ v j
  bad : Bad small X u v true

theorem step {X : ℕ} {u v : ℕ → ℝ} (h : Failure X u v) (k : ℕ) (hk : k ≤ 2) :
    ∃ u' v', Failure (child small k (side (u k) (v k)) X) u' v' ∧
      ∀ j, j ≠ k → u' j = u j ∧ v' j = v j :=
  have h' := descend small pre k X h.hu h.hv h.bad
  by
    rw [min_eq_left hk] at h'
    by_cases hp : u k ≤ v k
    · have hi := (if_pos hp).mp h'
      rw [side,if_pos hp]
      exact ⟨_,_,⟨h.hu,hi.1,hi.2⟩,fun j hj => ⟨rfl,updR_ne _ _ _ _ hj⟩⟩
    · have hi := (if_neg hp).mp h'
      rw [side,if_neg hp]
      exact ⟨_,_,⟨hi.1,hi.2.1,hi.2.2⟩,fun j hj =>
        ⟨updR_ne _ _ _ _ hj,updR_ne _ _ _ _ hj⟩⟩

def oct (X i j k : ℕ) := child small 2 k (child small 1 j (child small 0 i X))

theorem impossible {X : ℕ} {u v : ℕ → ℝ} (h : Failure X u v)
    (ok : Good small (oct X (side (u 0) (v 0)) (side (u 1) (v 1)) (side (u 2) (v 2)))) :
    False :=
  let ⟨_,_,h₁,e₁⟩ := step h 0 (by decide)
  let ⟨_,_,h₂,e₂⟩ := step h₁ 1 (by decide)
  let ⟨_,_,h₃,_⟩ := step h₂ 2 (by decide)
  let ⟨f,hx,hf,_,hlt⟩ := h₃.bad
  let a := e₁ 1 (by decide)
  let b := e₁ 2 (by decide)
  let c := e₂ 2 (by decide)
  by
    have eq := hx
    rw [c.1,c.2,a.1,a.2,b.1,b.2] at eq
    exact (not_lt_of_ge (ok f eq hf _ _ h₃.hu h₃.hv).1) (hlt rfl)

structure Four (X : ℕ) : Prop where
  h000 : Good small (oct X 0 0 0)
  h100 : Good small (oct X 1 0 0)
  h110 : Good small (oct X 1 1 0)
  h111 : Good small (oct X 1 1 1)

theorem Four.branch {X : ℕ} (h : Four X) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    Good small (oct X (side (1-x) x) (side (1-y) y) (side (1-z) z)) :=
  if hx : 1-x ≤ x then
    have hy : 1-y ≤ y := by linarith
    have hz : 1-z ≤ z := by linarith
    by simpa only [side,hx,hy,hz,if_true] using h.h000
  else if hy : 1-y ≤ y then
    have hz : 1-z ≤ z := by linarith
    by simpa only [side,if_neg hx,hy,hz,if_true] using h.h100
  else if hz : 1-z ≤ z then
    by simpa only [side,if_neg hx,if_neg hy,hz,if_true] using h.h110
  else by simpa only [side,if_neg hx,if_neg hy,if_neg hz] using h.h111

theorem sorted_sign {d X x : ℕ} (hX : rootOk box X = true)
    (hc : budget box (cfg d) = true)
    (hm : dominates box (cfg d) (rootX box X) x = true) (ht : Four x)
    (p q s : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1)
    (hpq : p ≤ q) (hqs : q ≤ s) : 0 ≤ pEval box X p q s :=
  let v := fun a : ℕ => if a = 0 then p else if a = 1 then q else s
  let u := fun a => 1 - v a
  let hv : ∀ a, 0 ≤ v a := fun a => by
    unfold v
    split_ifs <;> first | exact hp.1 | exact hq.1 | exact hs.1
  let hu : ∀ a, 0 ≤ u a := fun a => sub_nonneg.mpr
    (by unfold v; split_ifs <;> first | exact hp.2 | exact hq.2 | exact hs.2)
  le_of_not_gt fun h =>
    let hb := root_bad box X hX p q s p q s
      (by simp only [box, Plain.grid, Nat.cast_zero, Nat.cast_one, one_mul, sub_zero, zero_add]) (by simp only [box, Plain.grid, Nat.cast_zero, Nat.cast_one, one_mul, sub_zero, zero_add]) (by simp only [box, Plain.grid, Nat.cast_zero, Nat.cast_one, one_mul, sub_zero, zero_add])
      true h.le (fun _ => h)
    let hf : Failure x u v :=
      ⟨hu,hv,bad_slim (rootOk_eq _ _ hX).1 (capacity hc) hm hu hv hb⟩
    impossible hf (ht.branch hpq hqs)

private theorem unorder {r : Index}
    (h : ∀ u ∈ domain true, ∀ v ∈ domain true, ∀ w ∈ domain true, u ≤ v → v ≤ w →
      Prices.floorVal (Prices.offers r) ≤ estimate r true true true u v w) :
    TripleCheck r true true true :=
  let A := fun u v w => Prices.floorVal (Prices.offers r) ≤ estimate r true true true u v w
  let xy : ∀ u v w, A v u w → A u v w := fun u v w h' =>
    h'.trans_eq (by unfold estimate; rw [mixed_swap r true true v u]; ring)
  let yz : ∀ u v w, A u w v → A u v w := fun u v w h' =>
    h'.trans_eq (by unfold estimate; rw [mixed_swap r true true w v]; ring)
  let ins : ∀ u ∈ domain true, ∀ v ∈ domain true, ∀ w ∈ domain true, u ≤ v → A u v w :=
    fun u hu v hv w hw huv =>
      (le_total v w).elim (h u hu v hv w hw huv) fun hwv =>
        yz u v w ((le_total u w).elim
          (fun huw => h u hu w hw v hv huw hwv)
          (fun hwu => xy u w v (h w hw u hu v hv hwu huv)))
  fun u hu v hv w hw _ =>
    (le_total u v).elim (ins u hu v hv w hw) fun hvu => xy u v w (ins v hv u hu w hw hvu)

private theorem coord_mono {u v : ℝ} (h : u ≤ v) :
    (Code.span true).coord u ≤ (Code.span true).coord v :=
  let hw : (0:ℝ) ≤ Bern.width (Code.span true) :=
    by exact_mod_cast (show (0:ℤ) ≤ Bern.width (Code.span true) from (DrawingCounts.Triple.Trial.Code.span_pos .gm true).le)
  div_le_div_of_nonneg_right (by linarith only [h]) hw

theorem sorted_checked {r : Index} {d q X x : ℕ} (hp : 0 < d)
    (hX : rootOk box X = true) (hc : budget box (cfg q) = true)
    (hm : dominates box (cfg q) (rootX box X) x = true)
    (hg : Four x) (he : algebra r d X = true) : TripleCheck r true true true :=
  let hw : 0 < Bern.width (Code.span true) := DrawingCounts.Triple.Trial.Code.span_pos .gm true
  unorder fun u hu v hv w hw' huv hvw =>
    let ⟨hu',eu⟩ := Bern.Span.param hw (Code.span_in hu)
    let ⟨hv',ev⟩ := Bern.Span.param hw (Code.span_in hv)
    let ⟨hw'',ew⟩ := Bern.Span.param hw (Code.span_in hw')
    have hb := sorted_sign hX hc hm hg _ _ _ hu' hv' hw'' (coord_mono huv) (coord_mono hvw)
    have h₀ := div_nonneg hb (Nat.cast_nonneg (α := ℝ) d)
    have h₁ := h₀.trans_eq (R.agreesR_sound (a:=Code.program r true true true) (P:=box) (data:=X) hp he _ _ _).symm
    sub_nonneg.mp (by simpa only [Code.program_val,eu,ev,ew] using h₁)

#print axioms sorted_checked
end Thomson18.Histogram.Contacts
