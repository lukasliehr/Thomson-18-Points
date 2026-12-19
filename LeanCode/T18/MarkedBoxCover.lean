import T18.MarkedBoxApply

/-! Closed cover of the ordered product domain, including knots.
Choose the largest interval index with left endpoint at most the argument.
This choice is monotone even if the argument lies at a shared endpoint. -/
namespace Thomson18.Marked.Box12.Cover
open Thomson18.Marked.Box12.Bind
noncomputable section

def grid (p : Fin 9 → Patch) : Prop :=
  (p 0).lo = -1000 ∧ ∀ i, 0 < (p i).width ∧
    (744 ≤ (p i).lo+(p i).width ∨
       ∃ j, i < j ∧ (p j).lo = (p i).lo+(p i).width)

def selected (p : Fin 9 → Patch) (u : ℝ) (i : Fin 9) :=
  ((p i).lo:ℝ) ≤ 1000*u ∧ ∀ j, ((p j).lo:ℝ) ≤ 1000*u → j ≤ i

theorem select {p : Fin 9 → Patch} (h : grid p) {u : ℝ} (hu : Interval u) :
    ∃ i, selected p u i := by
  classical
  let S := Finset.univ.filter fun i => ((p i).lo:ℝ) ≤ 1000*u
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rw [h.1]
    norm_num
    linarith only [hu.1]⟩
  have he : S.Nonempty := ⟨0,h0⟩
  exact ⟨S.max' he,(Finset.mem_filter.mp (S.max'_mem he)).2,
    fun j hj => S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

theorem mono {p : Fin 9 → Patch} {u v : ℝ} {i j : Fin 9}
    (hi : selected p u i) (hj : selected p v j) (h : v ≤ u) : j ≤ i :=
  hi.2 j (hj.1.trans (mul_le_mul_of_nonneg_left h (by norm_num)))

theorem coord {p : Fin 9 → Patch} (h : grid p) {u : ℝ} (hu : Interval u)
    {i : Fin 9} (hi : selected p u i) : ∃ x, inside x ∧ (p i).coord x = u := by
  have hw : (0:ℝ) < (p i).width := by exact_mod_cast (h.2 i).1
  have hup : 1000*u ≤ (p i).lo + ((p i).width:ℝ) := by
    rcases (h.2 i).2 with hhi|⟨j,hij,hj⟩
    · exact le_trans (by linarith only [hu.2] : 1000*u ≤ 744) (by exact_mod_cast hhi)
    · by_contra! ht
      exact (not_le.mpr hij) (hi.2 j (by rw [hj,Int.cast_add,Int.cast_natCast]; exact ht.le))
  refine ⟨(1000*u-(p i).lo)/(p i).width,
    ⟨div_nonneg (sub_nonneg.mpr hi.1) hw.le,(div_le_one hw).mpr (by linarith only [hup])⟩,?_⟩
  rw [Patch.coord,mul_div_cancel₀ _ hw.ne']
  ring

def EndpointTest (r : Fin 19) :=
  ∀ u v w, Interval u → Interval v → Interval w → 0 ≤ det u v w →
    v ≤ u → w ≤ v → 0 ≤ L r u v w

theorem endpoint_test {r : Fin 19} {p : Fin 9 → Patch} {g : Fin 9 → Patch.Tests}
    {m : Model} {c : Fin 9 → Fin 9 → Fin 9 → Tree.Cell}
    (h : grid p) (hm : m.test (endpoint r) = true)
    (hu : ∀ i, Patch.signs m (p i) (g i) = true)
    (ht : ∀ i j k, k ≤ j → j ≤ i → Tree.accepts (c i j k) = true)
    (ha : ∀ i j k, k ≤ j → j ≤ i →
      tied (c i j k) (lower (endpoint r) (p i) (p j) (p k)) (c i j k).X = true)
    (hd : ∀ i j k, k ≤ j → j ≤ i →
      tied (c i j k) (guard (p i) (p j) (p k)) (c i j k).Y = true) :
    EndpointTest r := by
  intro u v w eu ev ew d huv hvw
  obtain ⟨i,hi⟩ := select h eu
  obtain ⟨j,hj⟩ := select h ev
  obtain ⟨k,hk⟩ := select h ew
  have hkj := mono hj hk hvw
  have hji := mono hi hj huv
  obtain ⟨x,hx,ex⟩ := coord h eu hi
  obtain ⟨y,hy,ey⟩ := coord h ev hj
  obtain ⟨z,hz,ez⟩ := coord h ew hk
  have hs := box hm (hu i) (hu j) (hu k) (ht i j k hkj hji)
    (ha i j k hkj hji) (hd i j k hkj hji) hx hy hz
  rw [ex,ey,ez] at hs
  exact hs eu ev ew d

#print axioms endpoint_test
end
end Thomson18.Marked.Box12.Cover
