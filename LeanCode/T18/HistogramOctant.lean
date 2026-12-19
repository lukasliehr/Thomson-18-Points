import T18.HistogramOrderCost

/-! Combine the four ordered initial cells with propagated strict
order checks at every depth. The initial equality belongs to side zero. -/
noncomputable section
namespace Thomson18.Histogram.Order
open CAP.Bernstein Crossing Crossing.Bern
open Mixed (thin side Failure oct)

theorem down {B : Box} {X Y : ℕ} {x u v : ℕ → ℝ} (h : Failure X Y u v)
    (hr : represents B u v x) (a : ℕ) (ha : a ≤ 2) :
    ∃ u' v', Failure (child thin a (side (u a) (v a)) X)
      (child thin a (side (u a) (v a)) Y) u' v' ∧
      represents (next B a (side (u a) (v a))) u' v' x ∧
      ∀ i, i ≠ a → u' i = u i ∧ v' i = v i :=
  have hX := descend thin Mixed.pre a X h.hu h.hv h.slack
  have hY := descend thin Mixed.pre a Y h.hu h.hv h.det
  by
    rw [min_eq_left ha] at hX hY
    by_cases hp : u a ≤ v a
    · have hi := (if_pos hp).mp hX
      have e := right hr a
      rw [min_eq_left ha] at e
      rw [side,if_pos hp]
      exact ⟨_,_,⟨h.hu,hi.1,hi.2,((if_pos hp).mp hY).2⟩,e,
        fun i hia => ⟨rfl,updR_ne _ _ _ _ hia⟩⟩
    · have hi := (if_neg hp).mp hX
      have e := left hr a
      rw [min_eq_left ha] at e
      rw [side,if_neg hp]
      exact ⟨_,_,⟨hi.1,hi.2.1,hi.2.2,((if_neg hp).mp hY).2.2⟩,e,
        fun i hia => ⟨updR_ne _ _ _ _ hia,updR_ne _ _ _ _ hia⟩⟩

def region (i j k : ℕ) := next (next (next unit 0 i) 1 j) 2 k
def Holds (X Y i j k : ℕ) :=
  SafeOn 0 (region i j k) (oct X i j k) (oct Y i j k)

structure Four (X Y : ℕ) : Prop where
  h000 : Holds X Y 0 0 0
  h100 : Holds X Y 1 0 0
  h110 : Holds X Y 1 1 0
  h111 : Holds X Y 1 1 1

theorem Four.branch {X Y : ℕ} (h : Four X Y) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    Holds X Y (side (1-x) x) (side (1-y) y) (side (1-z) z) :=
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

theorem Four.safe {X Y : ℕ} (h : Four X Y) : SafeOn 0 unit X Y :=
  fun x hs u v hr hu hv hX hY =>
    let h₀ : Failure X Y u v := ⟨hu,hv,hX,hY⟩
    let ⟨_,_,h₁,r₁,p₁⟩ := down h₀ hr 0 (by decide)
    let ⟨_,_,h₂,r₂,p₂⟩ := down h₁ r₁ 1 (by decide)
    let ⟨_,_,h₃,r₃,_⟩ := down h₂ r₂ 2 (by decide)
    let a := p₁ 1 (by decide)
    let b := p₁ 2 (by decide)
    let c := p₂ 2 (by decide)
    have he (i : ℕ) : u i = 1-x i ∧ v i = x i := by
      have h' := hr i
      simp only [unit,Axis.valid,Axis.value,Nat.cast_zero,Nat.cast_one,one_mul,zero_mul,zero_add] at h'
      exact ⟨by linarith only [h'.1,h'.2],h'.2⟩
    have hit := h.branch (hs.1 (by decide)) (hs.2 (by decide))
    by
      have hF := h₃
      have hR := r₃
      rw [c.1,c.2,a.1,a.2,b.1,b.2,(he 0).1,(he 0).2,(he 1).1,(he 1).2,(he 2).1,(he 2).2] at hF hR
      exact hit x hs _ _ hR hF.hu hF.hv hF.slack hF.det

#print axioms Four.safe
end Thomson18.Histogram.Order

