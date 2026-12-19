import T18.DrawingEmbedDebtWalk

/-!
Every earlier admissible diagonal stays admissible. The two leading
degree terms in its cost bound every later deletion on the path.
-/

noncomputable section
open Finset Thomson18.Drawing
open Thomson18.Queue (Vertex edge)
open scoped Classical

namespace Thomson18.Deletion.Trail

variable {T A : Atlas} {a b c d x u y v : Label} {n k r : ℕ}

/-- First two score fields, in units of 2^48. -/
def grade (i j : ℕ) := 256 * (i+j) + i*j

theorem grade_mono {i j i' j' : ℕ} (hi : i ≤ i') (hj : j ≤ j') :
    grade i j ≤ grade i' j' :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add hi hj)) (Nat.mul_le_mul hi hj)

theorem grade_comm (i j : ℕ) : grade i j = grade j i :=
  congrArg₂ Nat.add (congrArg (256 * ·) (Nat.add_comm i j)) (Nat.mul_comm i j)

theorem limit (env : A.Envelope n) (hn : n ≤ 5) (i : Label) :
    A.penalty i ≤ 11 * 2^28 :=
  have deg (j : Label) : A.degree j ≤ 11 := (env.1 j).trans (Nat.add_le_add_left hn 6)
  have bound (j : Label) (_ : j ∈ A.nbr i) : 2 ^ (4 * (A.degree j - 4)) ≤ (2:ℕ)^28 :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 (Nat.sub_le_sub_right (deg j) 4))
  (sum_le_sum bound).trans <|
    (show (∑ _ ∈ A.nbr i, (2:ℕ)^28) = A.degree i * 2^28 from
      by simp only [sum_const,smul_eq_mul,Atlas.degree]).trans_le (Nat.mul_le_mul_right _ (deg i))

theorem score_eq (A : Atlas) (i j : Label) :
    A.score i j = 2^48 * grade (A.degree i) (A.degree j) + A.penalty i + A.penalty j :=
  by simp only [Atlas.score,grade,Nat.mul_add,← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul]

theorem grade_le (env : A.Envelope n) (hn : n ≤ 5) (m : A.Least x y)
    (q : A.Allowed a b c d) :
    grade (A.degree x) (A.degree y) ≤ grade (A.degree a) (A.degree c) :=
  have cmp := (score_eq A x y).symm.trans_le ((m _ _ _ _ q).trans_eq (score_eq A a c))
  have ha := limit env hn a
  have hc := limit env hn c
  by omega

/-- Once a diagonal has been admitted, its two common neighbours
stay on its box and the smaller graph cannot supply any new ones. -/
theorem retain (s : A.Cut x u y v) (q : (A.split x u y v).Allowed a b c d) :
    A.Allowed a b c d :=
  ⟨prev_box s q.box,fun i e f => q.exact_two i (.inl e) (.inl f)⟩

theorem retain_path (path : T.Reverse A k) (q : T.Allowed a b c d) :
    A.Allowed a b c d :=
  Atlas.Reverse.rec (motive := fun B _ _ => B.Allowed a b c d)
    q (fun s _ _ _ ih => retain s ih) path

theorem ceiling (s : A.Cut x u y v) (m : A.Least x y)
    (env : A.Envelope n) (hn : n ≤ 5) (path : T.Reverse (A.split x u y v) k)
    (q : T.Allowed a b c d) :
    grade (A.degree x) (A.degree y) ≤ grade (T.degree a) (T.degree c) :=
  have drop (i : Label) : A.degree i ≤ T.degree i :=
    card_le_card (Debt.contained (.erase s m s.can_delete path) i)
  (grade_le env hn m (retain s (retain_path path q))).trans (grade_mono (drop a) (drop c))

/-- A cut at the current graph has an immediate observable bound. -/
theorem entry (s : A.Cut x u y v) (m : A.Least x y)
    (env : A.Envelope n) (hn : n ≤ 5) (q : (A.split x u y v).Allowed a b c d) :
    grade (A.degree x) (A.degree y) ≤
      grade ((A.split x u y v).degree a) ((A.split x u y v).degree c) :=
  ceiling s m env hn .start q

#print axioms ceiling
end Thomson18.Deletion.Trail
