import T18.FamilyArithmeticKron
import T18.FactorGram

/-! The capacity and expansion tests reconstruct exactly the signed witness
of Whole.Factor.decode. The fast Gram slots therefore refer to the original
products, not a fresh existentially chosen matrix. -/
noncomputable section
namespace Thomson18.Whole.Factor.FamilyArithmetic.Kron
open CAP CAP.Enum Finset
open FactorReplay (G row dense dense_rep mod16 getG)
set_option Elab.async false
set_option maxRecDepth 6000

theorem slot_row (n r : ℕ) (i : Label) :
    row n r i = slot 40 n (18*r+i.val) % 2^16 := by
  rw [row, dense_rep, slot_packSum 40 18 _ (fun _ _ => mod16) i.val i.isLt,
      slot_eq 720, slot_mod 40 _ 18 i.val i.isLt,
      show 720*r = 40*(18*r) by omega, slot_div 40 _ (18*r)]

theorem invert (x y : ℕ) (h : x = ((y % 2^16)+32768)%65536) :
    (if x < 32768 then (x:ℤ) else (x:ℤ)-65536) = ((y%2^16:ℕ):ℤ)-32768 := by
  split <;> omega

theorem mask16 (x : ℕ) : Nat.land x 65535 = x % 2^16 :=
  Nat.and_two_pow_sub_one_eq_mod x 16

theorem mod_form (a b : ℕ) : Nat.mod a b = a % b := rfl

theorem slot16 (x : ℕ) :
    Nat.mod (Nat.add (Nat.land x 65535) 32768) 65536 = ((x%2^16)+32768)%65536 := by
  rw [mod_form,Nat.add_eq,mask16]

theorem signed_slot {w n : ℕ} (h : encoded w n = true) {j : ℕ} (hj : j < 378) :
    signed w j = ((slot 40 n j % 2^16:ℕ):ℤ)-32768 :=
  let he := Nat.beq_eq.mp ((allBelow_iff _ _).mp h j hj)
  invert _ (slot 40 n j) (he.trans (slot16 (slot 40 n j)))

theorem recover {w n : ℕ} (h : encoded w n = true) (k : Fin 5)
    (t : Fin (rank k.val)) (i : Label) :
    decode 5 w k t i = FactorReplay.F n k.castSucc t i :=
  let r := start k.val + t.val
  let ho : offset k t i = 18*r + i.val := congrArg (· + i.val) (Nat.mul_comm r 18)
  let hs := signed_slot h (offset_lt (Or.inl rfl) k t i)
  let he := (congrArg (fun q => slot 40 n q % 2^16) ho).trans (slot_row n r i).symm
  hs.trans (congrArg (fun x : ℕ => (x:ℤ)-32768) he)

theorem product_eq {w n : ℕ} (h : encoded w n = true) (i j : Label) (k : Fin 5) :
    products (FactorReplay.F n) i j k.castSucc = products (decode 5 w) i j k :=
  (show (∑ r : Fin (rank k.val), decode 5 w k r i * decode 5 w k r j) =
      ∑ r : Fin (rank k.val), FactorReplay.F n k.castSucc r i * FactorReplay.F n k.castSucc r j from
    sum_congr rfl (fun r _ => congrArg₂ (· * ·) (recover h k r i) (recover h k r j))).symm

theorem gram_read {w n : ℕ} (h : encoded w n = true) (i j : Label) (k : Fin 5) :
    (slot 40 (G n k.castSucc) (i.val+19*j.val):ℤ) =
      17179869184 + products (decode 5 w) i j k :=
  (getG n k.castSucc i j).trans (congrArg (17179869184+·) (product_eq h i j k))

def trace (n : ℕ) := traces (G n 0) (G n 1) (G n 2) (G n 3) (G n 4)

private theorem sum5 (f : Fin 5 → ℤ) :
    (∑ k, f k) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp [Fin.sum_univ_succ]

theorem sum_cast (f : Fin 6 → ℤ) :
    (∑ k : Fin 5, f k.castSucc) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) :=
  sum5 (fun k => f k.castSucc)

theorem tr (n : ℕ) :
    (trace n:ℤ) = 90 * 17179869184 +
      ∑ k : Fin 5, ∑ i, products (FactorReplay.F n) i i k.castSucc := by
  rw [sum_cast (fun k : Fin 6 => ∑ i, products (FactorReplay.F n) i i k)]
  simp only [trace,traces,FactorReplay.S6_eq,Nat.cast_add,Nat.cast_zero,FactorReplay.diag_cast]
  ring

theorem trace_eq {w n : ℕ} (h : encoded w n = true) :
    (trace n:ℤ) = 90 * 17179869184 + ∑ k, ∑ i, products (decode 5 w) i i k := by
  rw [tr]
  exact congrArg (_ + ·) (sum_congr rfl fun k _ => sum_congr rfl fun i _ => product_eq h i i k)

end Thomson18.Whole.Factor.FamilyArithmetic.Kron

