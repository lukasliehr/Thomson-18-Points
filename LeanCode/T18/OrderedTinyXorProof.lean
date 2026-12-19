import T18.OrderedTinyXor
import T18.FactorTinyProof

/-! The extra bits of a lookup must vanish once their nonnegative sum is
less than 2^64. Thus an empty or mismatched slot can never be admitted. -/
noncomputable section
namespace Thomson18.Tiny.Ordinary.Xor
open CAP CAP.Enum Queue Zonal
open FactorReplay (force)
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

private theorem fields (w q : ℕ) (h : w ^^^ (q <<< 64) < 2^64) :
    w >>> 64 = q ∧ w ^^^ (q <<< 64) = w &&& (2^64-1) := by
  have z (i : ℕ) (hi : 64 ≤ i) : (w ^^^ (q <<< 64)).testBit i = false :=
    Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) hi))
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    have t := z (64+i) (by omega)
    rw [Nat.testBit_xor,Nat.testBit_shiftLeft,
      decide_eq_true (show 64+i ≥ 64 by omega), Bool.true_and, show 64+i-64 = i by omega] at t
    rw [Nat.testBit_shiftRight]
    revert t
    cases w.testBit (64+i) <;> cases q.testBit i <;> decide
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 64
    · rw [Nat.testBit_xor,Nat.testBit_shiftLeft,
        decide_eq_false (show ¬ i ≥ 64 by omega),Bool.false_and,
        decide_eq_true hi,Bool.and_true]
      cases w.testBit i <;> rfl
    · rw [z i (by omega),decide_eq_false hi,Bool.and_false]

private theorem recover (w q k : ℕ)
    (hs : q >>> 64 = if Nat.blt 0 w then label w + 1 else 0)
    (hl : q &&& (2^64-1) = priceWord w)
    (h : q ^^^ ((k+1) <<< 64) < 2^64) :
    q ^^^ ((k+1) <<< 64) = readAs w k := by
  obtain ⟨top,low⟩ := fields _ _ h
  have e := top.symm.trans hs
  have e0 : Nat.blt 0 w = true := by
    by_contra ne
    rw [if_neg ne] at e
    exact Nat.succ_ne_zero k e
  rw [if_pos e0] at e
  have ok : hit w k = true :=
    Bool.and_eq_true_iff.mpr ⟨Nat.beq_eq.mpr (Nat.succ.inj e.symm),e0⟩
  rw [readAs, if_pos ok]
  exact low.trans hl

variable {B : Bank} {V : Nat}

theorem take_eq (hb : 0 < B.size) (ha : agrees B V = true) (k : ℕ)
    (h : take B V k < 2^64) : take B V k = Tiny.read B k := by
  have hc := (allBelow_iff (validSlot B V) B.size).mp ha (pos B k) (Nat.mod_lt _ hb)
  have hs := Bool.and_eq_true_iff.mp hc
  rw [read_eq]
  exact recover _ _ k (Nat.beq_eq.mp hs.1) (Nat.beq_eq.mp hs.2) h

private theorem pull_eq (hb : 0 < B.size) (ha : agrees B V = true) (C G : ℕ)
    (i j : Label) (h : pull B V C G i j < 2^64) :
    pull B V C G i j = price B C G i j :=
  let k := 703 * family C i j + slot 10 G (i.val + 19*j.val)
  have hp : pull B V C G i j = take B V k := force k (take B V)
  hp.trans ((take_eq hb ha k (hp.symm.trans_lt h)).trans (plain_price _ _ _ _ _).symm)

private theorem cost_eq (hb : 0 < B.size) (ha : agrees B V = true)
    (C G : ℕ) (h : cost B V C G < 2^64) : cost B V C G = values B C G := by
  let p := fun i j : Label => pull B V C G i j
  have e : cost B V C G = pairs p := triangular (pull B V C G)
  rw [e, value_sum]
  unfold pairs
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases ij : i < j
  · rw [if_pos ij, if_pos ij]
    exact pull_eq hb ha C G i j ((FactorReplay.entry_le p i j ij).trans_lt
      ((FactorReplay.sum_spec p).trans_lt (e.symm.trans_lt h)))
  · rw [if_neg ij, if_neg ij]

private theorem to_accepted (hb : 0 < B.size) (ha : agrees B V = true)
    (C G t : ℕ) (h : small t (cost B V C G) = true) :
    accepted t (values B C G) = true := by
  have h₁ := Bool.and_eq_true_iff.mp h
  have h₂ : cost B V C G < 2^64 := Nat.blt_eq.mp h₁.1
  rw [← cost_eq hb ha C G h₂]
  exact Bool.and_eq_true_iff.mpr
    ⟨Nat.blt_eq.mpr (h₂.trans (by decide : 2^64 < bad)),h₁.2⟩

private theorem raw (f : ℕ → ℕ → ℕ) (C P Q : ℕ) :
    (frcN C fun c => frcN P fun p => frcN Q fun q =>
      frcN (Nat.add (Nat.mul p 19) q) fun u =>
        small (Nat.add (trace p) (trace q)) (f c u)) =
    small (trace P + trace Q) (f C (P*19+Q)) := by
  simp only [force,Nat.add_eq,Nat.mul_eq]

theorem sound {g n m : ℕ} (hb : 0 < B.size) (ha : agrees B V = true)
    (h : fast B V g n m = true) : Tiny.run B g n m = true := by
  rw [run_eq]
  exact to_accepted hb ha (PriceMatrix.pricing g) (joint n m) _
    ((raw (cost B V) (PriceMatrix.pricing g) (gram n 18) (gram m 9)).symm.trans h)

#print axioms sound
end Thomson18.Tiny.Ordinary.Xor

