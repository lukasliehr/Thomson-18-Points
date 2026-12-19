import T18.FamilyArithmeticTrace
import T18.FamilyArithmeticKronScore
import T18.TraceBudget

/-! The extra trace hypothesis implies every omitted packing guard.
Each sign correction is still subtracted in full. -/
noncomputable section
namespace Thomson18.Whole.Factor.FamilyArithmetic.Trace
open CAP CAP.Enum Queue Finset
open Kron (vect atPair)
open FactorReplay (G force S6)
set_option Elab.async false

theorem limit (t : ℕ) (x : ℤ) (he : (t:ℤ) = 90*17179869184+x)
    (h : small t = true) : x < 30*2^30 :=
  let hb : t < 1578400481280 := Nat.blt_eq.mp h
  by omega

def Guard (v : Fin 6 → ℕ) : Prop :=
  S6 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) + 2*FactorReplay.debit v < 119185342464

theorem guard {w n : ℕ} (he : Kron.encoded w n = true) (ht : small (Kron.trace n) = true)
    (i j : Vertex) (hij : i < j) : Guard (vect (atPair n i j)) :=
  let htr : TraceBudget.mass (decode 5 w) < 30*2^30 :=
    limit (Kron.trace n) _ (Kron.trace_eq he) ht
  TraceBudget.packed htr i j hij _ (by
    rw [Kron.vect_spec he,Fin.sum_univ_castSucc]
    simp only [last_eq,abs_zero,add_zero,ext_eq (Kron.wide_spec he i j),products])

theorem restore {v : Fin 6 → ℕ} (h : Guard v) (c p : ℕ) : Core.ok c p v = ok c p v := by
  have hb : Nat.blt (Nat.add (S6 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
      (Nat.mul 2 (Core.debit v))) 119185342464 = true := Nat.blt_eq.mpr h
  simp only [Core.ok,ok,force,hb,Bool.true_and]

def part (m : ℕ → ℕ) (u n : ℕ) :=
  pair m u (G n 0) (G n 1) (G n 2) (G n 3) (G n 4)

theorem vals_eq (m : ℕ → ℕ) (u : ℕ) (g : Fin 6 → ℕ) (i j : Vertex) (hi : i < j) :
    pair m u (g 0) (g 1) (g 2) (g 3) (g 4) i j =
      allBelow (fun k =>
        if Nat.beq (bits (m (pairNo i j)) k) 1 then
          ok k (slot 64 u (pairNo i j)) (vect fun t => slot 40 (g t) (i.val+19*j.val))
        else true) 15 := by
  simp only [pair,if_pos hi,force,evalAt,several,vect,Nat.add_eq,Nat.mul_eq]

theorem restore_pair (m : ℕ → ℕ) (u : ℕ) (g : Fin 6 → ℕ) (i j : Vertex)
    (h : i < j → Guard (vect fun t => slot 40 (g t) (i.val+19*j.val))) :
    Kron.pair m u (g 0) (g 1) (g 2) (g 3) (g 4) i j =
      pair m u (g 0) (g 1) (g 2) (g 3) (g 4) i j :=
  if hij : i < j then
    by rw [Kron.vals_eq m u g i j hij, vals_eq m u g i j hij]
       simp only [restore (h hij)]
  else
    by simp only [pair,Kron.pair,if_neg hij]

theorem restore_all {w n : ℕ} (he : Kron.encoded w n = true) (ht : small (Kron.trace n) = true)
    (m : ℕ → ℕ) (u : ℕ) : Kron.part m u n = part m u n :=
  funext fun i => funext fun j => restore_pair m u (G n) i j (guard he ht i j)


theorem unroll (m : ℕ → ℕ) (u n : ℕ) :
    matrix m u n =
      (small (Kron.trace n) &&
        (Kron.above (Kron.charged u) (Kron.trace n) && allPairs (part m u n))) :=
  (Kron.force_body (body m u) (G n 0) (G n 1) (G n 2) (G n 3) (G n 4)).trans
    (force (Kron.trace n)
      (fun t => small t && (Kron.above (Kron.charged u) t && allPairs (part m u n))))

theorem packed_eq (m : ℕ → ℕ) (w u : ℕ) :
    passed m w u =
      (Nat.blt w (1 <<< 6048) &&
        (Kron.encoded w (Kron.expand w) && matrix m u (Kron.expand w))) :=
  congrArg (fun b => Nat.blt w (1 <<< 6048) && b)
    (force (Kron.expand w) (fun n => Kron.encoded w n && matrix m u n))

theorem implies {m : ℕ → ℕ} {w u : ℕ} (h : passed m w u = true) :
    Kron.passed m w u = true :=
  let ⟨hw,h0⟩ := Bool.and_eq_true_iff.mp ((packed_eq m w u).symm.trans h)
  let ⟨he,hm⟩ := Bool.and_eq_true_iff.mp h0
  let ⟨ht,ha⟩ := Bool.and_eq_true_iff.mp ((unroll m u (Kron.expand w)).symm.trans hm)
  have e := restore_all he ht m u
  have hc : Kron.matrix m u (Kron.expand w) = true :=
    (Kron.matrix_eq m u (Kron.expand w)).trans (by rw [e]; exact ha)
  (Kron.packed_eq m w u).trans
    (Bool.and_eq_true_iff.mpr ⟨hw,Bool.and_eq_true_iff.mpr ⟨he,hc⟩⟩)

theorem sound {m : ℕ → ℕ} {w u : ℕ} (h : passed m w u = true) :
    w < capacity 5 ∧ Bounds m w (price u) := Kron.sound (implies h)

#print axioms sound
end Thomson18.Whole.Factor.FamilyArithmetic.Trace

