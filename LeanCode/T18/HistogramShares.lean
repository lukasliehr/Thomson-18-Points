import T18.DrawingCountAssembly

/-! Distribution of the six histogram shares. Each term depends on the
edge type of the pair and the two edge types to the third vertex.
The total is exactly the signed extra price in T18.PriceCost. -/
noncomputable section
namespace Thomson18.Histogram
open scoped RealInnerProductSpace Classical
open Finset CAP.Wsos CAP.ThreePoint Labelled DrawingCounts DrawingCounts.Triple Crossing

open CAP.UniPos

def lo (a : Bool) : ℝ := if a then 37/100 else -1
def hi (a : Bool) : ℝ := if a then 744/1000 else 37/100
def domain (a : Bool) := Set.Icc (lo a) (hi a)
def scale (a : Bool) (u : ℝ) := (2*u-hi a-lo a)/(hi a-lo a)
def slots (C : Prices.Column) (a : Bool) := if a then C.edge else C.free

def pay (C : Prices.Column) (a b c : Bool) (u : ℝ) : ℝ :=
  let t := slots C a
  let raw := if b then (if c then t.two else t.one) else (if c then t.one else t.zero)
  pEvalG Prices.params raw (scale a u) / 2^49

theorem pay_flip (C : Prices.Column) (a b c : Bool) (u : ℝ) :
    pay C a b c u = pay C a c b u := by cases b <;> cases c <;> rfl

def eval (s : Prices.Shares) (x : ℝ) (n : ℕ) : ℝ :=
  pEvalG Prices.params (if n = 0 then s.zero else if n = 1 then s.one else s.two) x

theorem pay_expand (C : Prices.Column) (a b c : Bool) (u : ℝ) :
    pay C a b c u =
    let g := eval (slots C a) (scale a u)
    (g 0 + (e b + e c)*(g 1-g 0) + (e b*e c)*(g 0 - 2*g 1 + g 2)) / 2^49 := by
  cases b <;> cases c <;> norm_num [pay,eval,e] <;> ring

variable {Y : Configuration} {i j : Label}

theorem edge_iff (Y : Configuration) (i j : Label) :
    edge Y i j = true ↔ Queue.Contact Y i j := by
  simp only [edge,decide_eq_true_eq,mem_neighbors, Queue.Contact]
  norm_num [ne_comm]

theorem flag_eq (Y : Configuration) (i j : Label) :
    (Prices.flag Y i j : ℝ) = contact Y i j := by
  rw [← e_edge, e]
  by_cases h : Queue.Contact Y i j
  · simp [Prices.flag,h,(edge_iff Y i j).mpr h]
  · simp [Prices.flag,h,mt (edge_iff Y i j).mp h]

theorem shared_eq (Y : Configuration) (i j : Label) :
    shared Y i j = ((Queue.both Y i j).card:ℝ) :=
  let he : neighbors Y i ∩ neighbors Y j = Queue.both Y i j :=
    ext fun k => by simp only [mem_inter, Queue.both,mem_filter,mem_univ,true_and,
      ← edge_iff,edge,decide_eq_true_eq]
  congrArg (fun s : Finset Label => (s.card:ℝ)) he

theorem raw_one_nonneg (Y : Configuration) (hn : i ≠ j) :
    2 * Prices.flag Y i j + 2 * (Queue.both Y i j).card ≤ degree Y i + degree Y j :=
  let hpos : ∀ a b, 0 ≤ e a + e b - 2 * (e a * e b) :=
    fun a b => by cases a <;> cases b <;> norm_num [e]
  have hs := sum_nonneg (s := Star.rest i j)
    (fun k _ => hpos (edge Y i k) (edge Y j k))
  have h : 2 * (Prices.flag Y i j:ℝ) + 2 * ((Queue.both Y i j).card:ℝ) ≤
      (degree Y i:ℝ) + degree Y j := by
    simp only [e_edge, sum_sub_distrib, sum_add_distrib, ← mul_sum,
      rest_degree Y hn, rest_degree' Y hn, rest_shared,shared_eq] at hs
    rw [flag_eq]
    linarith only [hs]
  by exact_mod_cast h

theorem histogram_link (hd : Degrees Y) (C : Prices.Column) (i j : Label) :
    let k := Prices.bins false Y i j
    Prices.selected C k = slots C (edge Y i j) ∧
      ∀ u, Prices.shift k u = scale (edge Y i j) u :=
  let hn := (Prices.decode_bins false hd i j).2.2.1
  by
    simp only [Prices.selected,Prices.shift, Prices.width,Prices.left,hn,Prices.flag,slots,scale,lo,hi]
    by_cases h : Queue.Contact Y i j
    · simp [h,(edge_iff Y i j).mpr h]
      intro u
      ring
    · simp [h, Bool.eq_false_iff.mpr (mt (edge_iff Y i j).mp h)]
      intro u
      ring

def total (C : Prices.Column) (Y : Configuration) (i j : Label) :=
  ∑ k ∈ Star.rest i j, pay C (edge Y i j) (edge Y i k) (edge Y j k) ⟪Y i,Y j⟫

theorem total_swap (C : Prices.Column) (Y : Configuration) (i j : Label) :
    total C Y i j = total C Y j i :=
  let he : Star.rest i j = Star.rest j i := erase_right_comm
  by
    rw [total,total,he,real_inner_comm (Y i) (Y j),edge_symm Y i j]
    exact sum_congr rfl fun k _ => pay_flip _ _ _ _ _

theorem total_eq (C : Prices.Column) (hd : Degrees Y) (hn : i ≠ j) :
    total C Y i j = Prices.hvalue C Y i j / 2^49 :=
  let eq := (Prices.decode_bins false hd i j).2.2
  let hp := histogram_link hd C i j
  let h₁ : 2 * Prices.flag Y i j ≤ degree Y i + degree Y j :=
    (Nat.le_add_right _ _).trans (raw_one_nonneg Y hn)
  let h₂ : 2 * (Queue.both Y i j).card ≤ degree Y i + degree Y j - 2 * Prices.flag Y i j :=
    Nat.le_sub_of_add_le (by rw [add_comm];exact raw_one_nonneg Y hn)
  let h₃ : degree Y i + degree Y j ≤ 16 :=
    (Nat.add_le_add (hd.upper i) (hd.upper j)).trans (by decide)
  by
    simp only [total,pay_expand,e_edge,← sum_div,sum_add_distrib,← sum_mul,
      rest_degree Y hn,rest_degree' Y hn,rest_shared,shared_eq,sum_const,nsmul_eq_mul,
      Star.rest_size hn,Nat.cast_ofNat, Prices.hvalue,Prices.shareSum,hp.1,hp.2,eval,
      Prices.m0, Prices.m1, eq.1, eq.2.1, eq.2.2, Prices.deg, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub h₁, Nat.cast_sub h₂, Nat.cast_sub h₃, flag_eq]
    norm_num
    ring

theorem total_extra (C : Prices.Column) (hd : Degrees Y) (hn : i ≠ j) :
    total C Y i j = Prices.extra C Y i j :=
  if h : i ≤ j then by
    rw [Prices.extra, min_eq_left h, max_eq_right h, total_eq C hd hn]
  else
    let h' := (lt_of_not_ge h).le
    by rw [Prices.extra,min_eq_right h',max_eq_left h',total_swap,total_eq C hd hn.symm]

end Thomson18.Histogram

