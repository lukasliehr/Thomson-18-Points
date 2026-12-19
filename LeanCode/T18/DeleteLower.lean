import T18.DeleteRank

/-!
A lower bound for the first diagonal on every successful deletion
path. This applies even at a seed, before the first marked pair exists.
-/

noncomputable section
open Finset Thomson18.Drawing
open scoped Classical
namespace Thomson18.Deletion.Trail

variable {T A : Atlas} {a b c d x u y v : Label} {n k r : ℕ}

def high (t : ℕ) : ℕ := if 6 ≤ t then 1 else 0
def low (t : ℕ) : ℕ := if t = 4 then 1 else 0

/-- Account for a change in a local statistic at exactly the two ends. -/
theorem sum_change (s : A.Cut x u y v) (f l h : ℕ → ℕ)
    (step : ∀ i, 4 ≤ i → f (i+1) + l i ≤ f i + h i) :
    (∑ i, f ((A.split x u y v).degree i)) + l (A.degree x) + l (A.degree y) ≤
      (∑ i, f (A.degree i)) + h (A.degree x) + h (A.degree y) :=
  have ne := (s.old.dist s.reg).2.1
  have point (i : Label) (_ : i ∈ univ) :
      f ((A.split x u y v).degree i) + (if i=x then l (A.degree x) else 0) +
        (if i=y then l (A.degree y) else 0) ≤
      f (A.degree i) + (if i=x then h (A.degree x) else 0) +
        (if i=y then h (A.degree y) else 0) :=
    if hx : i = x then by simpa [hx,s.deg,ne] using step (A.degree x) (s.reg.degree x)
    else if hy : i = y then by simpa [hy,s.deg,ne.symm] using step (A.degree y) (s.reg.degree y)
    else by simp [s.deg,hx,hy]
  by simpa only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] using sum_le_sum point

theorem surplus_change (s : A.Cut x u y v) :
    (A.split x u y v).surplus ≤ A.surplus + high (A.degree x) + high (A.degree y) :=
  have step (i : ℕ) (_ : 4 ≤ i) : i+1-6+0 ≤ i-6+(if 6 ≤ i then 1 else 0) := by grind
  by simpa only [Atlas.surplus,Nat.add_zero] using sum_change s (· - 6) (fun _ => 0) high step

theorem fours_change (s : A.Cut x u y v) :
    Debt.fours (A.split x u y v) + low (A.degree x) + low (A.degree y) ≤ Debt.fours A :=
  have step (i : ℕ) (e : 4 ≤ i) : (if i+1 = 4 then 1 else 0) +
      (if i = 4 then 1 else 0) ≤ (if i = 4 then 1 else 0) + 0 := by grind
  by simpa only [low,Debt.fours,sum_boole,Nat.cast_id,Nat.add_zero] using
    sum_change s low low (fun _ => 0) step

theorem at_most_one {i j : ℕ} (h : grade i j < grade 6 6) : high i + high j ≤ 1 :=
  have bad : ¬(6 ≤ i ∧ 6 ≤ j) := fun w => h.not_ge (grade_mono w.1 w.2)
  show (if 6 ≤ i then 1 else 0) + (if 6 ≤ j then 1 else 0) ≤ 1 from by grind

theorem pays_four {i j : ℕ} (hi : 4 ≤ i) (hj : 4 ≤ j) (h : grade i j < grade 5 6) :
    high i + high j ≤ low i + low j :=
  have bad : ¬(5 ≤ i ∧ 6 ≤ j) := fun w => h.not_ge (grade_mono w.1 w.2)
  have rev : ¬(6 ≤ i ∧ 5 ≤ j) := fun w =>
    h.not_ge ((grade_comm _ _).trans_le (grade_mono w.1 w.2))
  show (if 6 ≤ i then 1 else 0) + (if 6 ≤ j then 1 else 0) ≤
    (if i = 4 then 1 else 0) + (if j = 4 then 1 else 0) from by grind

/-- All deletions are subject to the same upper bound r. -/
structure Lower (T : Atlas) (n r : ℕ) : Prop where
  point : ∀ i, 6 < T.degree i → grade 4 (T.degree i - 1) ≤ r
  single : r < grade 6 6 → T.surplus ≤ n
  weak : r < grade 5 6 → T.surplus + Debt.fours T ≤ 6

theorem Lower.pull (s : A.Cut x u y v)
    (cmp : grade (A.degree x) (A.degree y) ≤ r) (child : Lower A n r) :
    Lower (A.split x u y v) (n+1) r :=
  have hx : 4 ≤ A.degree x := s.reg.degree _
  have hy : 4 ≤ A.degree y := s.reg.degree _
  have point (i) (hi : 6 < (A.split x u y v).degree i) :
      grade 4 ((A.split x u y v).degree i - 1) ≤ r :=
    if ix : i=x then
      have eq : (A.split x u y v).degree i = A.degree x + 1 :=
        (congrArg (A.split x u y v).degree ix).trans s.more_x
      (congrArg (fun z => grade 4 (z-1)) eq).trans_le
        ((grade_comm 4 (A.degree x)).trans_le ((grade_mono le_rfl hy).trans cmp))
    else if iy : i=y then
      have eq : (A.split x u y v).degree i = A.degree y + 1 :=
        (congrArg (A.split x u y v).degree iy).trans s.more_y
      (congrArg (fun z => grade 4 (z-1)) eq).trans_le ((grade_mono hx le_rfl).trans cmp)
    else
      have eq : (A.split x u y v).degree i = A.degree i := congrArg Finset.card (s.still ix iy)
      (congrArg (fun z => grade 4 (z-1)) eq).trans_le (child.point i (hi.trans_eq eq))
  have inc := surplus_change s
  have one (hr : r < grade 6 6) : (A.split x u y v).surplus ≤ n + 1 :=
    have bound := at_most_one (cmp.trans_lt hr)
    have good := child.single hr
    by omega
  have few (hr : r < grade 5 6) :
      (A.split x u y v).surplus + Debt.fours (A.split x u y v) ≤ 6 :=
    have bound := pays_four hx hy (cmp.trans_lt hr)
    have good := child.weak hr
    have count := fours_change s
    by omega
  ⟨point,one,few⟩

theorem end_lower (env : A.Envelope 0) : Lower A 0 r :=
  ⟨fun i hi => False.elim (hi.not_ge (env.1 i)),fun _ => env.2.2,
    fun _ => Nat.add_le_add env.2.2 env.2.1⟩

theorem across (path : T.Reverse A k) (q : T.Allowed a b c d) :
    ∀ n, A.Envelope n → n+k ≤ 5 → Lower A n (grade (T.degree a) (T.degree c)) →
      Lower T (n+k) (grade (T.degree a) (T.degree c)) :=
  let r := grade (T.degree a) (T.degree c)
  Atlas.Reverse.rec
    (motive := fun B j _ => ∀ n, B.Envelope n → n+j ≤ 5 → Lower B n r → Lower T (n+j) r)
    (fun _ _ _ h => h)
    (fun {_ _ _ _ _ j} s m _ h ih l env len child =>
      have eq : l+1+j = l+(j+1) := by omega
      have cmp := ceiling s m env (by omega) h q
      eq ▸ ih (l+1) (s.bounds env) (eq.trans_le len) (Lower.pull s cmp child))
    path

theorem Lower.more (h : Lower T n r) (hn : n ≤ k) : Lower T k r :=
  ⟨h.point,fun m => (h.single m).trans hn,h.weak⟩

theorem lower_from_mark (goal : Debt.Goal T n) (hn : n ≤ 5) (q : T.Allowed a b c d) :
    Lower T n (grade (T.degree a) (T.degree c)) :=
  have ⟨_,_,hk,path,env⟩ := goal
  have le := (Nat.zero_add _).trans_le hk
  (across path q 0 env (le.trans hn) (end_lower env)).more le

theorem lower_from_cut (s : A.Cut x u y v) (goal : Debt.Goal A n) (hn : n ≤ 5) :
    Lower (A.split x u y v) (n+1) (grade (A.degree x) (A.degree y)) :=
  Lower.pull s le_rfl (lower_from_mark goal hn s.allow)

#print axioms lower_from_cut
end Thomson18.Deletion.Trail
