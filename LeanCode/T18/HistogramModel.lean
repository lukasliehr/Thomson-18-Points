import T18.HistogramShares
import T18.HistogramData

/-! The nine C06 Gram and directed-force models. These use the same two edge
classes as the affine count comparison, but the six extra shares are the
actual power-basis polynomials used by the price-column verifier. -/
noncomputable section
namespace Thomson18.Histogram
open scoped RealInnerProductSpace Classical
open Finset CAP.Wsos CAP.ThreePoint Labelled DrawingCounts DrawingCounts.Triple Crossing


abbrev Index := Fin 9
abbrev Order := Fin 12
abbrev Slot := Fin 16

def rad (r : Index) (a : Bool) := if a then (record r).edge else (record r).free
def row (r : Index) (k : Order) := (record r).roots.getD k.val ⟨0,0,0⟩

def factor (r : Index) (k : Order) : Matrix Slot Slot ℤ :=
  let B := row r k
  fun i j =>
    if i.val < B.dim ∧ j.val < B.dim then Price.entry B.packed (B.dim*i.val+j.val)
    else 0

def root (r : Index) (k : Order) := Labelled.gram (factor r k) 49
def feat (r : Index) (k : Order) (a : Bool) (u : ℝ) (i : Slot) :=
  let B := row r k
  if i.val < B.dim ∧ (i.val < B.nc ↔ a = false)
  then tV (scale a u) (i.val - if a then B.nc else 0) else 0

def form (r : Index) (a b : Bool) (u v w : ℝ) :=
  ∑ k, (∑ j, ∑ i, feat r k a u i * root r k i j * feat r k b v j) *
    Zonal.Q k.val u v w

theorem form_swap (r : Index) (a b : Bool) (u v w : ℝ) :
    form r a b u v w = form r b a v u w :=
  sum_congr rfl fun k _ =>
    have h : ∀ i j, root r k i j = root r k j i :=
      fun i j => by simpa [root] using (gram_psd (factor r k) 49).isHermitian.apply j i
    by
      rw [Price.q_symm u v w,sum_comm]
      exact congrArg (· * _) (sum_congr rfl fun i _ =>
        sum_congr rfl fun j _ => by rw [h i j]; ring)

def raw (r : Index) (Y : Configuration) (i j h : Label) :=
  if i = j ∨ i = h then (0:ℝ)
  else form r (edge Y i j) (edge Y i h) ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫

def table (r : Index) (Y : Configuration) (i : Label) (k : Order) : Matrix Label Slot ℝ :=
  fun j z => if i = j then 0 else feat r k (edge Y i j) ⟪Y i,Y j⟫ z

theorem raw_eq (r : Index) (Y : Configuration) (i j h : Label) :
    raw r Y i j h = ∑ k, (table r Y i k * root r k * (table r Y i k).conjTranspose) j h *
      Zonal.Q k.val ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫ := by
  by_cases e : i = j ∨ i = h
  · rcases e with e|e <;> simp [raw,e,Matrix.mul_apply,table]
  · have ⟨h₁,h₂⟩ := not_or.mp e
    rw [raw,if_neg e,form]
    exact sum_congr rfl fun k _ => congrArg (· * _) (Eq.symm <| by
      rw [Matrix.mul_apply]
      exact sum_congr rfl fun z _ => by
        rw [Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,sum_mul]
        simp only [table,if_neg h₁,if_neg h₂])

variable {Y : Configuration} {i j k : Label} {r : Index}

theorem raw_nonneg (r : Index) (ha : Admissible Y) (i : Label) :
    0 ≤ ∑ j, ∑ h, raw r Y i j h :=
  let f := fun (k : Order) j h => (table r Y i k * root r k * (table r Y i k).conjTranspose) j h *
      Zonal.Q k.val ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫
  calc
    0 ≤ ∑ k, ∑ j, ∑ h, f k j h :=
      sum_nonneg fun k _ => Labelled.at_root ha _
        ((gram_psd (factor r k) 49).mul_mul_conjTranspose_same (table r Y i k)) _
    _ = ∑ j, ∑ k, ∑ h, f k j h := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm.trans
      (sum_congr rfl fun _ _ => (raw_eq _ _ _ _ _).symm)

def fn (r : Index) (a : Bool) (u : ℝ) := Trial.norm (rad r a).st (scale a u)
def term (r : Index) (a : Bool) (u : ℝ) :=
  Trial.norm (rad r a).h (scale a u) - ((rad r a).ep : ℝ)/2^49
def deriv (r : Index) (a : Bool) (u : ℝ) := Trial.norm (rad r a).q (scale a u)
def radius (r : Index) (a : Bool) := ((rad r a).er : ℝ)/2^49

def weight (r : Index) (Y : Configuration) (i j : Label) := fn r (edge Y i j) ⟪Y i,Y j⟫
def net (r : Index) (Y : Configuration) := adjusted Y (raw r Y) (weight r Y)

theorem net_nonneg (r : Index) (ha : Admissible Y) (hs : Gap.Stationary Y) (i : Label) :
    0 ≤ ∑ j, ∑ k, net r Y i j k := by
  simpa only [net,adjusted,sum_sub_distrib,force_zero hs,sub_zero] using raw_nonneg r ha i

theorem net_zero (r : Index) (Y : Configuration) (i : Label) : net r Y i i i = 0 :=
  sub_eq_zero.mpr ((show raw r Y i i i = 0 by simp [raw]).trans
    (force_coincident Y (weight r Y) i i).1.symm)

theorem net_pair (r : Index) (ha : Admissible Y) (hn : i ≠ j) :
    Labelled.diagonal (net r Y) i j =
      2*form r (edge Y i j) (edge Y i j) ⟪Y i,Y j⟫ ⟪Y i,Y j⟫ 1 -
        (1 + ⟪Y i,Y j⟫)*fn r (edge Y i j) ⟪Y i,Y j⟫ * ‖Y i-Y j‖⁻¹ := by
  simp only [Labelled.diagonal,net,adjusted,raw,hn,hn.symm,or_true,true_or,
    ite_true,ite_false,or_self,real_inner_self_eq_norm_sq,ha.2,one_pow,
    (force_coincident Y (weight r Y) i j).1,(force_coincident Y (weight r Y) i j).2,
    (force_coincident Y (weight r Y) j i).1,(force_coincident Y (weight r Y) j i).2,
    force_pair ha _ hn,force_pair ha _ hn.symm,weight,norm_sub_rev (Y j) (Y i),
    real_inner_comm (Y i) (Y j),edge_symm Y i j]
  ring

def amount (r : Index) (a : Bool) (u : ℝ) :=
  term r a u - 2*form r a a u u 1 - 2*Trial.zonal (Prices.offers r).Z 1 u

def share (r : Index) (a b c : Bool) (u : ℝ) :=
  amount r a u / 16 + pay (Prices.columns r) a b c u

def distribute (r : Index) (Y : Configuration) (i j k : Label) :=
  share r (edge Y i j) (edge Y i k) (edge Y j k) ⟪Y i,Y j⟫

theorem share_sum (r : Index) (hd : Degrees Y) (hn : i ≠ j) :
    (∑ k, if i ≠ k ∧ j ≠ k then distribute r Y i j k else 0) =
      amount r (edge Y i j) ⟪Y i,Y j⟫ + Prices.extra (Prices.columns r) Y i j :=
  have hr : univ.filter (fun k : Label => i ≠ k ∧ j ≠ k) = Star.rest i j :=
    ext fun k => by simp only [mem_filter,mem_univ,true_and,Star.mem_rest]
  have hc (u : ℝ) : ∑ _ ∈ Star.rest i j, u/16 = u := by
    rw [sum_const,nsmul_eq_mul,Star.rest_size hn,Nat.cast_ofNat]
    ring
  by
    rw [← sum_filter,hr,← total_extra _ hd hn]
    simp only [distribute,share,sum_add_distrib,hc,total]

end Thomson18.Histogram

