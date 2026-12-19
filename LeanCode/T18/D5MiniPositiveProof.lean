import T18.D5MiniPositive
import T18.D5MiniProof
import T18.FamilyArithmeticTraceProof

/-! The five sign masks and one trace test justify replacing all 153
debits and width tests. Failure selects the full signed path. -/
noncomputable section
namespace Thomson18.Whole.Factor.Direct.Mini.Positive
open CAP CAP.Enum Queue FamilyArithmetic
open FactorReplay (force G S6 neg loss)
set_option Elab.async false
set_option maxHeartbeats 130000
set_option maxRecDepth 3200

private theorem high_mask : ∀ i j : Vertex, i < j →
    FactorFast.cHIU.testBit (34 + 40*(i.val+19*j.val)) = true := by decide +kernel

private theorem digit {x : ℕ} (h : x.testBit 34 = true) : 17179869184 ≤ x :=
  le_of_not_gt fun hh => Bool.false_ne_true ((Nat.testBit_lt_two_pow
    (show x < 2^34 from hh)).symm.trans h)

theorem pos_slot {x : ℕ} (hx : FactorFast.posOK x = true) {i j : Vertex} (h : i < j) :
    17179869184 ≤ slot 40 x (i.val+19*j.val) := by
  have hh : x &&& FactorFast.cHIU = FactorFast.cHIU := Nat.beq_eq.mp hx
  apply digit
  rw [slot_eq,Nat.testBit_mod_two_pow,decide_eq_true (by decide : 34<40),
    Bool.true_and,← Nat.testBit_add]
  simpa only [Nat.testBit_and,high_mask i j h,Bool.and_true] using
    congrArg (fun y : ℕ => y.testBit (34 + 40*(i.val+19*j.val))) hh

private theorem neg_slot {x : ℕ} (hx : 17179869184 ≤ x) : neg x = 0 := Nat.sub_eq_zero_of_le hx

private theorem no_debit {a b c d e : ℕ}
    (ha : 17179869184 ≤ a) (hb : 17179869184 ≤ b) (hc : 17179869184 ≤ c)
    (hd : 17179869184 ≤ d) (he : 17179869184 ≤ e) :
    loss a b c d e 17179869184 = 0 := by
  rw [loss,neg_slot ha,neg_slot hb,neg_slot hc,neg_slot hd,neg_slot he]
  rfl

private def raw (k a b c d e h : ℕ) :=
  FactorReplay.bound 192 (FactorReplay.combine 192 (col k) a b c d e 17179869184) h 0

private def full (k a b c d e h : ℕ) :=
  FactorReplay.value 192 (col k) a b c d e 17179869184 h

private theorem width {a b c d e : ℕ} (h : Trace.Guard (Kron.vec a b c d e)) :
    Nat.blt (Nat.add (S6 a b c d e 17179869184)
      (Nat.mul 2 (loss a b c d e 17179869184))) 119185342464 = true :=
  Nat.blt_eq.mpr h

private theorem raw_eq (k a b c d e h : ℕ) (hb : Trace.Guard (Kron.vec a b c d e))
    (hz : loss a b c d e 17179869184 = 0) :
    raw k a b c d e h = full k a b c d e h := by
  rw [full,FactorReplay.value,force,if_pos (width hb),hz]
  rfl

private def liftOp (f : Op) (T H a b c d e p : ℕ) :=
  frcN (getCode T (ti p)) fun k =>
    if Nat.blt k 15 then
      frcN (gi p) fun r => f k (read a r) (read b r) (read c r) (read d r) (read e r) (hint H p)
    else FactorReplay.bad

private theorem liftOp_eq (f g : Op) (T H a b c d e : ℕ) (i j : Vertex) (hi : i < j)
    (h : ∀ k, let q := i.val+19*j.val
              f k (slot 40 a q) (slot 40 b q) (slot 40 c q) (slot 40 d q) (slot 40 e q)
                (hint H (pairNo i j)) =
              g k (slot 40 a q) (slot 40 b q) (slot 40 c q) (slot 40 d q) (slot 40 e q)
                (hint H (pairNo i j))) :
    liftOp f T H a b c d e (pairNo i j) = liftOp g T H a b c d e (pairNo i j) := by
  simp only [liftOp,force,read_correct _ hi,h]

private theorem price_eq (T H a b c d e : ℕ) (i j : Vertex) (hij : i < j)
    (h : guard a b c d e = true)
    (hb : let q := i.val+19*j.val
          Trace.Guard (Kron.vec (slot 40 a q) (slot 40 b q) (slot 40 c q) (slot 40 d q)
            (slot 40 e q))) :
    price T H a b c d e (pairNo i j) = plain T H a b c d e (pairNo i j) := by
  simp only [guard,Bool.and_eq_true_iff] at h
  obtain ⟨_,ha,hb',hc,hd,he⟩ := h
  have hz := no_debit (pos_slot ha hij) (pos_slot hb' hij) (pos_slot hc hij)
    (pos_slot hd hij) (pos_slot he hij)
  exact liftOp_eq raw full T H a b c d e i j hij (fun k => raw_eq k _ _ _ _ _ _ hb hz)

private theorem bill_eq (T H : ℕ) (g : Fin 6 → ℕ)
    (h : guard (g 0) (g 1) (g 2) (g 3) (g 4) = true)
    (hb : ∀ i j : Vertex, i < j →
        Trace.Guard (Kron.vect (fun k => slot 40 (g k) (i.val+19*j.val)))) :
    bill price T H (g 0) (g 1) (g 2) (g 3) (g 4) =
      quoteSum T H (g 0) (g 1) (g 2) (g 3) (g 4) :=
  congrArg (fun n => frcN n fun z =>
    FactorReplay.totalOK z (Nat.add (Kron.traces (g 0) (g 1) (g 2) (g 3) (g 4)) 309237645312))
    (sum_eq (price T H (g 0) (g 1) (g 2) (g 3) (g 4))
      (atEdge T H (g 0) (g 1) (g 2) (g 3) (g 4))
      (fun i j hij =>
        (price_eq T H (g 0) (g 1) (g 2) (g 3) (g 4) i j hij h (hb i j hij)).trans
        (plain_eq T H _ _ _ _ _ i j hij)))

theorem body_eq (T H n : ℕ) :
    body T H (G n 0) (G n 1) (G n 2) (G n 3) (G n 4) =
      quoteSum T H (G n 0) (G n 1) (G n 2) (G n 3) (G n 4) := by
  unfold body
  split
  next h =>
    obtain ⟨w,_,he⟩ := Kron.exists_encoded n
    have ht : Trace.small (Kron.trace n) = true := (Bool.and_eq_true_iff.mp h).1
    exact bill_eq T H (G n) h (Trace.guard he ht)
  next => exact Mini.bill_eq T H _ _ _ _ _

theorem test_eq (T H n : ℕ) : test T H n = matrix T H n :=
  (Kron.force_body (body T H) (G n 0) (G n 1) (G n 2) (G n 3) (G n 4)).trans
    ((body_eq T H n).trans
      (Kron.force_body (quoteSum T H) (G n 0) (G n 1) (G n 2) (G n 3) (G n 4)).symm)

theorem run_eq : Positive.run = Mini.run plain :=
  congrArg execute
    (funext fun T => funext fun H => funext fun n =>
      (test_eq T H n).trans (matrix_eq T H n).symm)

theorem run_sound {b : Block} {x : ℕ} (h : run b x = true) :
    Staged (key b (pos x)) :=
  Mini.run_sound (b := b) (x := x) ((congrArg (fun f => f b x) run_eq).symm.trans h)

theorem valid_plain {b : Block} {xs : List ℕ} (v : Valid b xs) :
    allList (Mini.run plain b) xs = true :=
  (congrArg (fun f : Block → ℕ → Bool => allList (f b) xs) run_eq).symm.trans v

theorem from_slot {b : Block} {xs : List ℕ} (h : Valid b xs)
    {i : ℕ} (hi : i ∈ xs.map pos) : Staged (key b i) :=
  Mini.from_slot (valid_plain h) hi

theorem finish {b : Block} {xs : List ℕ} (v : Valid b xs) (h : covers b xs = true) :
    Checked b := Mini.checked (valid_plain v) h

#print axioms test_eq
#print axioms run_sound
#print axioms finish
end Thomson18.Whole.Factor.Direct.Mini.Positive
