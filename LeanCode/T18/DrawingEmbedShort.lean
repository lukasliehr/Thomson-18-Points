import T18.DrawingEmbedRoutes
import T18.DrawingEmbedPacked

/-!
Short rejection witnesses for the preferred-contraction checker. A
difference in the degree or the first neighbour sum suffices to settle
most comparisons. No large lexicographic key need be computed in these
cases. Permutations and degree masks are checked using the packed rules.
-/
noncomputable section
open CAP.Enum
open Thomson18.Queue (Vertex vertex edge applyCode allV allV_sound allPairs)
open Thomson18.Drawing Finset
open scoped Classical
namespace Thomson18.Generation.Priority

variable {G : AdjTable} {i j x y : Vertex}

theorem sum_bound {f : Vertex → ℕ} {k : ℕ} (h : ∀ i, f i ≤ k) (i : Vertex) :
    localSum G f i ≤ degree G i * k := by
  rw [localSum,degree,sumV_eq,sumV_eq,Finset.sum_mul]
  exact sum_le_sum fun j _ => by cases hj : G i j <;> simp [h]

theorem degree_upper (G : AdjTable) (i : Vertex) : degree G i ≤ 18 :=
  by rw [degree_eq]; exact (card_le_univ _).trans (by decide)

theorem first_upper (G : AdjTable) (i : Vertex) : first G i ≤ 324 :=
  (sum_bound (G := G) (degree_upper G) i).trans <| Nat.mul_le_mul_right 18 (degree_upper G i)

theorem square_upper (G : AdjTable) (i : Vertex) : degree G i ^ 2 ≤ 324 :=
  pow_le_pow_left₀ (Nat.zero_le _) (degree_upper G i) 2

theorem small_sig (G : AdjTable) (i : Vertex) :
    signature G i < 2^44 :=
  have a := sum_bound (G := G) (square_upper G) i
  have b := sum_bound (G := G) (first_upper G) i
  have c := first_upper G i
  have d := degree_upper G i
  by unfold signature; omega

theorem primary_lt (h : degree G i ≤ 11) (s : first G i < first G j) :
    rating false G i < rating false G j :=
  have a := sum_bound (G := G) (square_upper G) i
  have b := sum_bound (G := G) (first_upper G) i
  by simp only [rating,Bool.false_eq_true,↓reduceIte,signature]; omega

def earlier (d f : Vertex → ℕ) (i j : Vertex) : Bool :=
  Nat.blt (d i) (d j) || (Nat.beq (d i) (d j) && Nat.ble (d i) 11 && Nat.blt (f i) (f j))

theorem earlier_spec (h : earlier (degree G) (first G) i j = true) :
    degree G i < degree G j ∨
      (degree G i = degree G j ∧ rating false G i < rating false G j) :=
  (Bool.or_eq_true_iff.mp h).imp Nat.blt_eq.mp fun k =>
    have ⟨t,e⟩ := Bool.and_eq_true_iff.mp k
    have ⟨d,a⟩ := Bool.and_eq_true_iff.mp t
    ⟨Nat.beq_eq.mp d,primary_lt (Nat.ble_eq.mp a) (Nat.blt_eq.mp e)⟩

theorem earlier_cost (h : earlier (degree G) (first G) i j = true) :
    cost false G i < cost false G j :=
  (earlier_spec h).elim
    (fun d => by simp only [cost,rating,Bool.false_eq_true,↓reduceIte]; have := small_sig G i; omega)
    (fun e => by unfold cost; rw [e.1]; exact Nat.add_lt_add_left e.2 _)

def spoke (G : AdjTable) (u z : Vertex) : Bool :=
  G u z && allV fun i =>
    !(i != z && G u i && !G z i) || allV fun j =>
      !(j != u && !G u j && G z j) || !G i j

theorem spoke_sound (h : spoke G x y = true) : good G x y = true :=
  have ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  by
    refine Bool.and_eq_true_iff.mpr ⟨a,?_⟩
    unfold allPairs allV
    refine (allBelow_iff _ _).mpr fun i _ => ?_
    refine (allBelow_iff _ _).mpr fun j _ => ?_
    have e := allV_sound b (vertex i)
    rcases Bool.or_eq_true_iff.mp e with c | c
    · simp only [Bool.not_eq_true',Bool.and_eq_false_iff] at c
      simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff]
      tauto
    · have f := allV_sound c (vertex j)
      simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff] at f ⊢
      tauto

def lower (G : AdjTable) (d : Vertex → ℕ) (u v k z : Vertex) : Bool :=
  (Nat.blt 0 (d k) && earlier d (localSum G d) k u) ||
  (earlier d (localSum G d) z v && spoke G u z)

theorem lower_ok {u v k z : Vertex} (h : lower G (degree G) u v k z = true) :
    cheaper false G u v k z = true :=
  (Bool.or_eq_true_iff.mp h).elim
    (fun a => Bool.or_eq_true_iff.mpr (.inl <| Bool.and_eq_true_iff.mpr
      ⟨(Bool.and_eq_true_iff.mp a).1, by
        simpa only [Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] using
          earlier_spec (G := G) (i := k) (j := u) (Bool.and_eq_true_iff.mp a).2⟩))
    (fun a => Bool.or_eq_true_iff.mpr (.inr <| Bool.and_eq_true_iff.mpr
      ⟨Nat.blt_eq.mpr <| earlier_cost (G := G) (i := z) (j := v) (Bool.and_eq_true_iff.mp a).1,
        spoke_sound (Bool.and_eq_true_iff.mp a).2⟩))

def quick (G : AdjTable) (d : Vertex → ℕ) (i j : Vertex) (z : ℕ) :=
  lower G d i j (applyCode z 0) (applyCode z 1) &&
  lower G d j i (applyCode z 2) (applyCode z 3)

theorem quick_ok {z : ℕ} (h : quick G (degree G) i j z = true) :
    reject false G i j z = true :=
  Bool.and_eq_true_iff.mpr ⟨lower_ok (Bool.and_eq_true_iff.mp h).1,
    lower_ok (Bool.and_eq_true_iff.mp h).2⟩

end Thomson18.Generation.Priority

