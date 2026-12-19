import T18.AnchorsSparse

/-! # Sparse polynomial evaluation agrees with all slots of the CAP array -/
noncomputable section
namespace Thomson18.Anchors
open CAP CAP.Bernstein Finset

theorem index_pair {n i i' j j' : ℕ} (hi : i ≤ n) (hi' : i' ≤ n) :
    (i + (n+1)*j = i' + (n+1)*j') ↔ i = i' ∧ j = j' :=
  ⟨fun e =>
    have eu := congrArg (· % (n+1)) e
    have ev := congrArg (· / (n+1)) e
    ⟨by simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi),
         Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi')] using eu,
     by simpa only [Nat.add_mul_div_left _ _ (Nat.succ_pos _),
         Nat.div_eq_of_lt (Nat.lt_succ_of_le hi), Nat.div_eq_of_lt (Nat.lt_succ_of_le hi'),
         zero_add] using ev⟩,
    fun h => by rw [h.1, h.2]⟩

def oneTerm (a : Mon) (x y z : ℝ) : ℝ := ((a.pos:ℝ)-a.neg)*x^a.i*y^a.j*z^a.k
def value (l : List Mon) (x y z : ℝ) := (l.map fun a => oneTerm a x y z).sum
def wt (n : ℕ) (l : List Mon) (e : ℕ) : ℝ :=
  (tally n Mon.pos e l : ℝ) - tally n Mon.neg e l

theorem wt_cons {n : ℕ} {a : Mon} {l : List Mon} (h : good n (a::l) = true)
    {i j k : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    wt n (a::l) (index n i j k) =
      (if i = a.i ∧ j = a.j ∧ k = a.k then (a.pos:ℝ)-a.neg else 0) +
        wt n l (index n i j k) :=
  let ⟨hi',hj',_,_⟩ := good_cons h
  let e := index n i j k
  have hkey : e = a.key n ↔ i = a.i ∧ j = a.j ∧ k = a.k :=
    (index_pair hi hi').trans (and_congr_right fun _ => index_pair hj hj')
  have t : ∀ f, tally n f e (a::l) = (if e = a.key n then f a else 0) + tally n f e l :=
    fun _ => rfl
  show wt n (a::l) e = _ + wt n l e from by
    simp only [wt, t, hkey, Nat.cast_add]
    split <;> push_cast <;> ring

theorem weight_sum (n : ℕ) (l : List Mon) (h : good n l = true) (x y z : ℝ) :
    (∑ k ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i ∈ range (n+1),
      wt n l (index n i j k) * x^i*y^j*z^k) = value l x y z := by
  induction l with
  | nil => simp [wt,tally,value]
  | cons a l ih =>
    let ⟨hi,hj,hk,hl⟩ := good_cons h
    have e : ∀ k j i, i < n+1 → j < n+1 →
        wt n (a::l) (index n i j k) * x^i*y^j*z^k =
        (if i = a.i then if j = a.j then if k = a.k then oneTerm a x y z else 0 else 0 else 0) +
          wt n l (index n i j k) * x^i*y^j*z^k := fun k j i hu hv => by
      rw [wt_cons h (Nat.le_of_lt_succ hu) (Nat.le_of_lt_succ hv)]
      split_ifs <;> simp_all only [add_mul, zero_mul, oneTerm] <;> grind
    have go := sum_congr (s₁ := range (n+1)) rfl fun k _ =>
      sum_congr (s₁ := range (n+1)) rfl fun j hv =>
        sum_congr (s₁ := range (n+1)) rfl fun i hu => e k j i (mem_range.mp hu) (mem_range.mp hv)
    rw [go]
    simp only [sum_add_distrib, ih hl, sum_ite_eq', mem_range, Nat.lt_succ_of_le hi,
      Nat.lt_succ_of_le hj, Nat.lt_succ_of_le hk, if_true]
    rfl

theorem sparse_eq {p : Params} {l : List Mon} (h : valid p l = true) (x y z : ℝ) :
    pEval p (pack p l) x y z = value l x y z :=
  Eq.trans (sum_congr (s₁ := range (p.n+1)) rfl fun k hk =>
    sum_congr (s₁ := range (p.n+1)) rfl fun j hj =>
      sum_congr (s₁ := range (p.n+1)) rfl fun i hi =>
        have he := pack_coef h (index p.n i j k) (index_lt (Nat.le_of_lt_succ (mem_range.mp hi))
          (Nat.le_of_lt_succ (mem_range.mp hj)) (Nat.le_of_lt_succ (mem_range.mp hk)))
        show (coef p (pack p l) (index p.n i j k) : ℝ) * x^i*y^j*z^k =
           wt p.n l (index p.n i j k) * x^i*y^j*z^k from by
          rw [he, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
          rfl)
    (weight_sum _ _ (Bool.and_eq_true_iff.mp h).2 x y z)

end Thomson18.Anchors

