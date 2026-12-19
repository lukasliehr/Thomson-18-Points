import T18.Penalty

/-! A05. Contact valence and the five C05 rows. Padded pole classes
and the degree sum follow the corresponding T17 degree argument. -/

open scoped RealInnerProductSpace
noncomputable section
namespace Thomson18.DrawingCounts
open Finset

def neighbors (Y : Configuration) (i : Fin 18) : Finset (Fin 18) :=
  (univ.erase i).filter fun j => 0.37 ≤ ⟪Y i,Y j⟫

def degree (Y : Configuration) (i : Fin 18) := (neighbors Y i).card

theorem mem_neighbors {Y : Configuration} {i j : Fin 18} :
    j ∈ neighbors Y i ↔ j ≠ i ∧ 0.37 ≤ ⟪Y i,Y j⟫ := by
  simp [neighbors]

structure PoleTests (Y : Configuration) : Prop where
  low : ∀ i (A : Finset (Fin 18)), i ∉ A → A.card = 3 →
    (∀ j, j ≠ i → j ∉ A → ⟪Y i,Y j⟫ ≤ 0.37) → 120.08833538 < energy Y
  high : ∀ i (A : Finset (Fin 18)), i ∉ A → A.card = 7 →
    (∀ j ∈ A, 0.37 ≤ ⟪Y i,Y j⟫) → 120.08582969 < energy Y

theorem degree_lower {Y : Configuration} (ht : PoleTests Y) (hu : energy Y ≤ U)
    (i : Fin 18) : 4 ≤ degree Y i :=
  le_of_not_gt fun h =>
    have hlo : (neighbors Y i).card ≤ 3 := Nat.le_of_lt_succ h
    have hsub : neighbors Y i ⊆ univ.erase i := filter_subset _ _
    have hsize : 3 ≤ (univ.erase i).card := by simp
    let ⟨A, ha, hb, hn⟩ := exists_subsuperset_card_eq hsub hlo hsize
    have hp := ht.low i A (fun e => notMem_erase i univ (hb e)) hn fun j hj hjA =>
      le_trans (le_of_not_ge (fun hv => hjA (ha (mem_neighbors.mpr ⟨hj, hv⟩)))) (by norm_num)
    by linarith only [hp, show energy Y ≤ 120084467448 / 10^9 from hu]

theorem degree_upper {Y : Configuration} (ht : PoleTests Y) (hu : energy Y ≤ U)
    (i : Fin 18) : degree Y i ≤ 6 :=
  le_of_not_gt fun h =>
    have hhi : 7 ≤ (neighbors Y i).card := h
    let ⟨A, _, hb, hn⟩ := exists_subsuperset_card_eq (empty_subset (neighbors Y i))
      (by simp) hhi
    have hp := ht.high i A (fun e => (mem_neighbors.mp (hb e)).1 rfl) hn
      (fun _ hj => (mem_neighbors.mp (hb hj)).2)
    by linarith only [hp, show energy Y ≤ 120084467448 / 10^9 from hu]

def sumDeg (Y : Configuration) : ℕ := ∑ i, degree Y i
def nDeg (Y : Configuration) (k : ℕ) := (univ.filter fun i => degree Y i = k).card
def wedges (Y : Configuration) := ∑ i, (degree Y i).choose 2

theorem pointwise {d : ℕ} (hl : 4 ≤ d) (hu : d ≤ 6) :
    d.choose 2 + 15 = 5*d + (if d = 4 then 1 else 0) ∧
    d + (if d = 4 then 1 else 0) = 5 + (if d = 6 then 1 else 0) :=
  (show d = 4 ∨ d = 5 ∨ d = 6 by omega).elim
    (fun h => by simp [h, Nat.choose])
    (fun h => h.elim (fun e => by simp [e, Nat.choose]) (fun e => by simp [e, Nat.choose]))


structure Degrees (Y : Configuration) : Prop where
  lower : ∀ i, 4 ≤ degree Y i
  upper : ∀ i, degree Y i ≤ 6

theorem valid_degrees {Y : Configuration} (ht : PoleTests Y) (hu : energy Y ≤ U) : Degrees Y :=
  ⟨degree_lower ht hu, degree_upper ht hu⟩

theorem degree_counts {Y : Configuration} (hd : Degrees Y) :
    wedges Y + 270 = 5 * sumDeg Y + nDeg Y 4 ∧
    sumDeg Y + nDeg Y 4 = 90 + nDeg Y 6 :=
  have h := fun i => pointwise (hd.lower i) (hd.upper i)
  ⟨by simpa [wedges, nDeg, sumDeg, sum_add_distrib, ← mul_sum]
     using sum_congr (s₁ := univ) rfl (fun i _ => (h i).1),
   by simpa [nDeg, sumDeg, sum_add_distrib]
     using sum_congr (s₁ := univ) rfl (fun i _ => (h i).2)⟩

/-- Euler's formula, written with c−1 extra components and the sum of
    excess lengths of nontriangular faces. -/
structure DrawingStats (Y : Configuration) where
  edges : ℕ
  triangles : ℕ
  extraComponents : ℕ
  excess : ℕ
  twice : sumDeg Y = 2 * edges
  incidence : 3 * triangles ≤ 2 * edges
  euler : triangles + 64 = 2 * edges + 8 * extraComponents + excess


def common (Y : Configuration) (i j : Label) := (neighbors Y i ∩ neighbors Y j).card

def EdgeCommon (Y : Configuration) : Prop :=
  ∀ i j, j ∈ neighbors Y i → common Y i j ≤ 2

def H {Y : Configuration} (s : DrawingStats Y) : ℤ :=
  (s.triangles : ℤ) - 2 * s.edges + 64

def V {Y : Configuration} (s : DrawingStats Y) : ℤ :=
  (wedges Y : ℤ) - 10 * s.edges + 270

/-- Certificate 4.3. The last row is available only under both extra restrictions. -/
structure CountTests {Y : Configuration} (s : DrawingStats Y) : Prop where
  dH : -12529675696377 * H s > -12420211895304
  gm : 3845231417648 * (s.edges : ℤ) > 159608899169188
  hv : 3 * (s.edges : ℤ) - 1765981981165 * V s > -11935337543642
  hvm : -1928739802379 * (s.edges : ℤ) - 2410924752972 * V s > -104531931654706
  widemd : (∀ i, degree Y i ≤ 5) → EdgeCommon Y →
    1125902858665 * (s.edges : ℤ) - 1434342170418 * H s - 1194054791600 * V s >
      40179528029762

structure Reduced {Y : Configuration} (s : DrawingStats Y) : Prop where
  connected : s.extraComponents = 0
  triQuad : s.excess = 0
  minEdges : 43 ≤ s.edges
  maxEdges : s.edges ≤ 48
  maxFour : nDeg Y 4 ≤ 6
  sumFour : nDeg Y 4 + s.edges ≤ 52

theorem no_six {Y : Configuration} (hd : Degrees Y) (h : nDeg Y 6 = 0) :
    ∀ i, degree Y i ≤ 5 :=
  fun i => le_of_not_gt fun hi =>
    have he : degree Y i = 6 := le_antisymm (hd.upper i) hi
    have hi' : i ∈ (univ.filter fun j => degree Y j = 6) := mem_filter.mpr ⟨mem_univ _,he⟩
    have hm := card_eq_zero.mp (show (univ.filter fun j => degree Y j = 6).card = 0 from h)
    by simpa [hm] using hi'

set_option maxHeartbeats 800000 in
theorem reduce {Y : Configuration} (hd : Degrees Y) (s : DrawingStats Y)
    (ht : CountTests s) (hc : EdgeCommon Y) : Reduced s :=
  have he := s.euler
  have h₁ := ht.dH
  have h₂ := ht.gm
  have h₃ := ht.hv
  have h₄ := ht.hvm
  have hH : H s = (s.triangles : ℤ) - 2 * s.edges + 64 := rfl
  have hV : V s = (wedges Y : ℤ) - 10 * s.edges + 270 := rfl
  have hed := s.twice
  have hinc := s.incidence
  have ⟨hw,hdeg⟩ := degree_counts hd
  have h0 : H s = 0 := by omega
  have hm : 42 ≤ s.edges := by omega
  have hn : s.edges ≤ 48 := by omega
  have hv : V s = (nDeg Y 4 : ℤ) := by omega
  have hn4 : nDeg Y 4 ≤ 6 := by omega
  have hm4 : s.edges + nDeg Y 4 ≤ 52 := by omega
  have h43 : 43 ≤ s.edges := le_of_not_gt fun h =>
    have hsix : nDeg Y 6 = 0 := by omega
    have h₅ := ht.widemd (no_six hd hsix) hc
    by omega
  ⟨by omega, by omega, h43, hn, hn4, by omega⟩

end Thomson18.DrawingCounts

