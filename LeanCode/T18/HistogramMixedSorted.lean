import T18.HistogramMixedCore

/-! The all-noncontact case is symmetric. Sort the three products and
carry both possible counterexamples along the same three binary choices. -/
noncomputable section
namespace Thomson18.Histogram.Mixed
open CAP.Bernstein Crossing Crossing.Bern

def side (a b : ℝ) : ℕ := if a ≤ b then 0 else 1

structure Failure (X Y : ℕ) (u v : ℕ → ℝ) : Prop where
  hu : ∀ j, 0 ≤ u j
  hv : ∀ j, 0 ≤ v j
  slack : Bad thin X u v true
  det : Bad thin Y u v false

theorem step {X Y : ℕ} {u v : ℕ → ℝ} (h : Failure X Y u v) (k : ℕ) (hk : k ≤ 2) :
    ∃ u' v', Failure (child thin k (side (u k) (v k)) X)
      (child thin k (side (u k) (v k)) Y) u' v' ∧
      ∀ j, j ≠ k → u' j = u j ∧ v' j = v j :=
  have hX := descend thin pre k X h.hu h.hv h.slack
  have hY := descend thin pre k Y h.hu h.hv h.det
  by
    rw [min_eq_left hk] at hX hY
    by_cases hp : u k ≤ v k
    · have hi := (if_pos hp).mp hX
      rw [side,if_pos hp]
      exact ⟨_,_,⟨h.hu,hi.1,hi.2,((if_pos hp).mp hY).2⟩,
        fun j hj => ⟨rfl,updR_ne _ _ _ _ hj⟩⟩
    · have hi := (if_neg hp).mp hX
      rw [side,if_neg hp]
      exact ⟨_,_,⟨hi.1,hi.2.1,hi.2.2,((if_neg hp).mp hY).2.2⟩,fun j hj =>
        ⟨updR_ne _ _ _ _ hj,updR_ne _ _ _ _ hj⟩⟩

def oct (X i j k : ℕ) := child thin 2 k (child thin 1 j (child thin 0 i X))

theorem impossible {X Y : ℕ} {u v : ℕ → ℝ} (h : Failure X Y u v)
    (ok : Safe thin (oct X (side (u 0) (v 0)) (side (u 1) (v 1)) (side (u 2) (v 2)))
                    (oct Y (side (u 0) (v 0)) (side (u 1) (v 1)) (side (u 2) (v 2)))) :
    False :=
  let ⟨_,_,h₁,e₁⟩ := step h 0 (by decide)
  let ⟨_,_,h₂,e₂⟩ := step h₁ 1 (by decide)
  let ⟨_,_,h₃,_⟩ := step h₂ 2 (by decide)
  let a := e₁ 1 (by decide)
  let b := e₁ 2 (by decide)
  let c := e₂ 2 (by decide)
  by
    have h' := h₃
    rw [c.1,c.2,a.1,a.2,b.1,b.2] at h'
    exact ok _ _ h'.hu h'.hv h'.slack h'.det

structure Four (X Y : ℕ) : Prop where
  h000 : Safe thin (oct X 0 0 0) (oct Y 0 0 0)
  h100 : Safe thin (oct X 1 0 0) (oct Y 1 0 0)
  h110 : Safe thin (oct X 1 1 0) (oct Y 1 1 0)
  h111 : Safe thin (oct X 1 1 1) (oct Y 1 1 1)

theorem Four.branch {X Y : ℕ} (h : Four X Y) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    Safe thin (oct X (side (1-x) x) (side (1-y) y) (side (1-z) z))
      (oct Y (side (1-x) x) (side (1-y) y) (side (1-z) z)) :=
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

def geom := Shared.determinant false false false

theorem sorted_sign {q X x y : ℕ} (hc : (pack q X x).Verified)
    (ht : Four x y) (hy : y = geom.narrow)
    (p t s : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (ht' : 0 ≤ t ∧ t ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1)
    (hpt : p ≤ t) (hts : t ≤ s) (hg : pEval geom.wide geom.power p t s ≤ 0) :
    0 ≤ pEval wide X p t s :=
  let v := Shared.Array.args p t s
  let u := fun a => 1-v a
  let hv : ∀ a, 0 ≤ v a := fun a => by
    unfold v Shared.Array.args
    split_ifs <;> first | exact hp.1 | exact ht'.1 | exact hs.1
  let hu : ∀ a, 0 ≤ u a := fun a => sub_nonneg.mpr
    (by unfold v Shared.Array.args; split_ifs <;> first | exact hp.2 | exact ht'.2 | exact hs.2)
  let hD : Bad thin geom.narrow u v false :=
    Shared.Array.witness Shared.free.table p t s hp ht' hs false hg (fun f => by contradiction)
  le_of_not_gt fun h =>
    let hX : Bad thin x u v true := Shared.Array.witness hc p t s hp ht' hs true h.le (fun _ => h)
    let hf : Failure x y u v := ⟨hu,hv,hX,hy.symm ▸ hD⟩
    impossible hf (ht.branch hpt hts)


private theorem unorder {r : Index}
    (h : ∀ u ∈ domain false, ∀ v ∈ domain false, ∀ w ∈ domain false,
      u ≤ v → v ≤ w → 0 ≤ Bern.det u v w →
      Prices.floorVal (Prices.offers r) ≤ estimate r false false false u v w) :
    TripleCheck r false false false :=
  let A := fun u v w => 0 ≤ Bern.det u v w →
    Prices.floorVal (Prices.offers r) ≤ estimate r false false false u v w
  let xy : ∀ u v w, A v u w → A u v w := fun u v w h' hg =>
    let he : Bern.det u v w = Bern.det v u w := by unfold Bern.det; ring
    (h' (hg.trans_eq he)).trans_eq
      (by unfold estimate; rw [mixed_swap r false false v u]; ring)
  let yz : ∀ u v w, A u w v → A u v w := fun u v w h' hg =>
    let he : Bern.det u v w = Bern.det u w v := by unfold Bern.det; ring
    (h' (hg.trans_eq he)).trans_eq
      (by unfold estimate; rw [mixed_swap r false false w v]; ring)
  let ins : ∀ u ∈ domain false, ∀ v ∈ domain false, ∀ w ∈ domain false, u ≤ v → A u v w :=
    fun u hu v hv w hw huv =>
      (le_total v w).elim (h u hu v hv w hw huv) fun hwv =>
        yz u v w ((le_total u w).elim
          (fun huw => h u hu w hw v hv huw hwv)
          (fun hwu => xy u w v (h w hw u hu v hv hwu huv)))
  fun u hu v hv w hw =>
    (le_total u v).elim (ins u hu v hv w hw) fun hvu => xy u v w (ins v hv u hu w hw hvu)

theorem coord_mono {a : Bool} {u v : ℝ} (h : u ≤ v) :
    (Code.span a).coord u ≤ (Code.span a).coord v :=
  let hw : (0:ℝ) ≤ Bern.width (Code.span a) :=
    by exact_mod_cast (show (0:ℤ) ≤ Bern.width (Code.span a) from
      (DrawingCounts.Triple.Trial.Code.span_pos .gm a).le)
  div_le_div_of_nonneg_right (by linarith only [h]) hw

theorem sorted_checked {r : Index} {d q X x y : ℕ}
    (hp : (pack q X x).Verified) (ht : Four x y) (hy : y = geom.narrow)
    (hpos : 0 < d) (he : (Code.program r false false false).agreesR wide X d = true) :
    TripleCheck r false false false :=
  let ⟨hc,hw,_,_,ha⟩ := Shared.free.cone
  unorder fun u hu v hv w hw' huv hvw hdet =>
    let ⟨hu',eu⟩ := Bern.Span.param hw (Code.span_in hu)
    let ⟨hv',ev⟩ := Bern.Span.param hw (Code.span_in hv)
    let ⟨hw'',ew⟩ := Bern.Span.param hw (Code.span_in hw')
    let hd := Bern.negDet_le hc ha (x := (Code.span false).coord u)
      (y := (Code.span false).coord v) (z := (Code.span false).coord w)
      (by rw [eu,ev,ew]; exact hdet)
    have hb := sorted_sign hp ht hy _ _ _ hu' hv' hw'' (coord_mono huv) (coord_mono hvw) hd
    have h₀ := div_nonneg hb (Nat.cast_nonneg (α := ℝ) d)
    have h₁ := h₀.trans_eq (R.agreesR_sound hpos he _ _ _).symm
    sub_nonneg.mp (by simpa only [Code.program_val,eu,ev,ew] using h₁)

#print axioms sorted_checked
end Thomson18.Histogram.Mixed

