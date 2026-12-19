import T18.PermVector
import T18.PermBank
import T18.FamilyLink
import T18.QueueReduction

/-! Monotonicity of the two rounding steps. A single row table supplies
a genuine staged certificate for every graph that passes its total. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector
open CAP CAP.Enum Queue FamilyArithmetic
open FamilyCheck (code)
set_option Elab.async false
set_option maxHeartbeats 155000
set_option maxRecDepth 6000

def exactPrice (B : ℕ → ℕ) (T : ℕ) (i j : Vertex) :=
  slot 64 (B (code T i j)) (pairNo i j)

def pay (B : ℕ → ℕ) (T : ℕ) (i j : Label) : ℤ :=
  (exactPrice B T i j:ℤ) - 2^62

def credit (V : ℕ → ℕ) (T : ℕ) (i j : Vertex) :=
  bitPrice V (code T i j) i j

structure BankOK (B V : ℕ → ℕ) (w L base t : ℕ) : Prop where
  small : w < capacity 5
  encoding : Kron.encoded w (Kron.expand w) = true
  checked : valid B w = true
  mass : t = Kron.trace (Kron.expand w)
  paid : rounded B V L = true
  fixed : base = FactorReplay.sum (floorPrice L)

def Recognized (T : ℕ) := ∀ i j : Vertex, i < j → code T i j < 15

theorem allowance {B V : ℕ → ℕ} {L c : ℕ}
    (h : rounded B V L = true) (i j : Vertex) (hi : i < j) (hc : c < 15) :
    floorPrice L i j + bitPrice V c i j * 2^39 ≤ slot 64 (B c) (pairNo i j) := by
  have ha := allPairs_sound h i j
  rw [if_pos hi] at ha
  have h' := (allBelow_iff _ _).mp ha c hc
  simpa only [Nat.ble_eq,Nat.add_eq,Nat.shiftLeft_eq',Nat.shiftLeft_eq] using h'

theorem sum_credits (p q r : Label → Label → ℕ)
    (h : ∀ i j, i < j → p i j + q i j * 2^39 ≤ r i j) :
    FactorReplay.sum p + FactorReplay.sum q * 2^39 ≤ FactorReplay.sum r := by
  simp only [FactorReplay.sum_spec,Zonal.pairs,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i < j
  · simpa only [if_pos hij] using h i j hij
  · simp only [if_neg hij,zero_mul,add_zero,le_refl]

theorem raw_bound {B V : ℕ → ℕ} {w L base t T : ℕ}
    (h : BankOK B V w L base t) (hr : Recognized T) :
    base + FactorReplay.sum (credit V T) * 2^39 ≤ FactorReplay.sum (exactPrice B T) :=
  h.fixed.symm ▸ sum_credits (floorPrice L) (credit V T) (exactPrice B T)
    (fun i j hij => allowance h.paid i j hij (hr i j hij))

theorem mono {s u t : ℕ} (hlt : s ≤ u) (h : Kron.above s t = true) :
    Kron.above u t = true := by
  simp only [Kron.above,Nat.blt_eq,Nat.mul_eq,Nat.sub_eq,Nat.add_eq,Nat.shiftRight_eq',
    Nat.shiftRight_eq_div_pow] at h ⊢
  exact h.trans_le (Nat.mul_le_mul_right _
    (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right hlt _) _)))

theorem price_ok {B V : ℕ → ℕ} {w L base t T : ℕ}
    (h : BankOK B V w L base t) (hr : Recognized T) {u : ℕ}
    (hu : u ≤ FactorReplay.sum (credit V T))
    (he : Kron.above (Nat.add base (Nat.shiftLeft u 39)) t = true) :
    Zonal.accept (Zonal.total (decode 5 w) (pay B T)) := by
  have lower : Nat.add base (Nat.shiftLeft u 39) ≤ FactorReplay.sum (exactPrice B T) := by
    rw [Nat.add_eq,Nat.shiftLeft_eq',Nat.shiftLeft_eq]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _).trans (raw_bound h hr)
  have ht : (t:ℤ) = 90*17179869184 + ∑ k, ∑ i, products (decode 5 w) i i k :=
    (congrArg (Nat.cast : ℕ → ℤ) h.mass).trans (Kron.trace_eq h.encoding)
  exact Kron.threshold _ t _ _ (Kron.sub_bias (exactPrice B T)) ht (mono lower he)

theorem gives_rows {B V : ℕ → ℕ} {w L base t g : ℕ}
    (h : BankOK B V w L base t) (i j : Label) (hij : i < j)
    (hc : code (PriceMatrix.table g) i j < 15) :
    CoarseRows g i j .full (products (decode 5 w) i j) (pay B (PriceMatrix.table g) i j) := by
  have r := Permute.rows h.encoding h.checked hc i j hij
  have e := FamilyCheck.endpoints_of hc
  intro s hs a
  have v := r s hs a
  simpa only [pay,exactPrice,price,coarse,Stage.step,one_mul,knot,e,scale,if_true,
    familyKnot] using v

theorem staged {B V : ℕ → ℕ} {w L base t g : ℕ}
    (h : BankOK B V w L base t) (hr : Recognized (PriceMatrix.table g)) {u : ℕ}
    (hu : u ≤ FactorReplay.sum (credit V (PriceMatrix.table g)))
    (he : Kron.above (Nat.add base (Nat.shiftLeft u 39)) t = true) : Staged g :=
  ⟨w,h.small,pay B (PriceMatrix.table g),price_ok h hr hu he,
    fun i j hij => ⟨.full,gives_rows h i j hij (hr i j hij)⟩⟩

#print axioms sum_credits
#print axioms staged
end Thomson18.Whole.Factor.Permute.Vector
