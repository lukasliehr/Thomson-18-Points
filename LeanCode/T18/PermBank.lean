import T18.PermKernel
import T18.FamilyArithmeticKronScore

/-! Extract a price for any pair and any of the fifteen classes. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute
open FamilyArithmetic CAP CAP.Enum
open FactorReplay (G biasedGram)
set_option Elab.async false
set_option maxHeartbeats 130000
set_option maxRecDepth 4000

private def applyBank (B : ℕ → ℕ) (n : ℕ) : Bool :=
  frcN (biasedGram n 0 9) fun a =>
  frcN (biasedGram n 9 3) fun b =>
  frcN (biasedGram n 12 4) fun c =>
  frcN (biasedGram n 16 3) fun d =>
  frcN (biasedGram n 19 2) fun e =>
    bank B a b c d e

private theorem readBank (B : ℕ → ℕ) (n : ℕ) :
    applyBank B n = bank B (G n 0) (G n 1) (G n 2) (G n 3) (G n 4) :=
  Kron.force_body (bank B) (G n 0) (G n 1) (G n 2) (G n 3) (G n 4)

private theorem oneClass {c : ℕ} {B : ℕ → ℕ} {a b d e f : ℕ}
    (h : bank B a b d e f = true) (hc : c < 15) :
    Queue.allPairs (Kron.pair (fun _ => Nat.shiftLeft 1 c) (B c) a b d e f) = true :=
  (allBelow_iff (fun z =>
    Queue.allPairs (Kron.pair (fun _ => Nat.shiftLeft 1 z) (B z) a b d e f)) 15).mp h c hc

private theorem singleton (c : ℕ) : (Nat.shiftLeft 1 c).testBit c = true :=
  show ((1:ℕ) <<< c).testBit c = true from by simp [Nat.one_shiftLeft,Nat.testBit_two_pow]

private theorem bankRows {w c n : ℕ} {B : ℕ → ℕ} (hw : Kron.encoded w n = true)
    (h : applyBank B n = true) (hc : c < 15) (i j : Label) (hij : i < j) :
    FamilyRows c (products (decode 5 w) i j) (FamilyArithmetic.price (B c) i j) :=
  have hm : Queue.allPairs (Kron.part (fun _ => Nat.shiftLeft 1 c) (B c) n) = true :=
    oneClass (B := B) (a := G n 0) (b := G n 1) (d := G n 2)
      (e := G n 3) (f := G n 4) ((readBank B n).symm.trans h) hc
  Kron.price_rows (w := w) (n := n) (m := fun _ => Nat.shiftLeft 1 c)
    (u := B c) hw hm i j hij c hc (singleton c)

theorem rows {w c : ℕ} {B : ℕ → ℕ}
    (hw : Kron.encoded w (Kron.expand w) = true) (h : valid B w = true)
    (hc : c < 15) (i j : Label) (hij : i < j) :
    FamilyRows c (products (decode 5 w) i j) (FamilyArithmetic.price (B c) i j) :=
  bankRows (w := w) (n := Kron.expand w) (B := B) (c := c)
    hw ((FactorReplay.force (Kron.expand w) (applyBank B)).symm.trans h) hc i j hij

#print axioms rows
end Thomson18.Whole.Factor.Permute
