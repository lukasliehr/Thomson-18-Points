import T18.FactorCheck
import CAP.Core.PackedLemmas

/-! A packed filter selects the whole-census records with the factor tag.
A failed 12-bit equality contributes a low flag. Every successful equality
must be covered by some checked record of the corresponding block. -/
namespace Thomson18.FactorReplay
open CAP CAP.Enum Whole
noncomputable section

def collapse (x : ℕ) : ℕ :=
  let p := x ||| (x >>> 1)
  let q := p ||| (p >>> 2)
  let r := q ||| (q >>> 4)
  r ||| (r >>> 4)

theorem collapse_false (x i : ℕ) (h : ∀ j, j < 12 → x.testBit (j+i) = false) :
    (collapse x).testBit i = false := by
  have h0 : x.testBit i = false := by simpa using h 0 (by decide)
  simp only [collapse,Nat.testBit_or,Nat.testBit_shiftRight,← Nat.add_assoc,
    Nat.reduceAdd, h0, h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide),
    h 7 (by decide), h 8 (by decide), h 9 (by decide), h 10 (by decide),
    h 11 (by decide), Bool.or_false]

theorem bit_slot (x i j : ℕ) (hj : j < 12) :
    (slot 12 x i).testBit j = x.testBit (j+12*i) := by
  rw [slot_eq, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_add]

def flags (b : Block) : ℕ := collapse (b.tags ^^^ (11 * ones 12 b.n))

theorem ones_slot (n a i : ℕ) (ha : a < 2^12) (hi : i < n) :
    slot 12 (a * ones 12 n) i = a := by
  rw [ones_eq 12 _ (by decide), ← packSum_const]
  exact slot_packSum _ _ _ (fun _ _ => ha) _ hi

theorem flag_false (b : Block) (i : ℕ) (hi : i < b.n) (ht : tag b i = 11) :
    (flags b).testBit (12*i) = false :=
  let he : slot 12 b.tags i = 11 := by
    simpa only [slot,tag,show mask 12 = 4095 by decide,Nat.land_eq,Nat.and_comm] using ht
  collapse_false _ _ fun j hj => by
    rw [Nat.testBit_xor, ← bit_slot _ _ _ hj, ← bit_slot _ _ _ hj, he,
      ones_slot b.n 11 i (by decide) hi, Bool.xor_self]

def markers (xs : List ℕ) : ℕ :=
  xs.foldr (fun i w => (1 <<< (12*i)) ||| w) 0

theorem marked (i : ℕ) : ∀ xs, (markers xs).testBit (12*i) = true → i ∈ xs
  | [], h => by simp [markers] at h
  | j::xs, h =>
      let he : ((1 <<< (12*j)) ||| markers xs).testBit (12*i) = true := h
      let hh : j = i ∨ (markers xs).testBit (12*i) = true := by
        simpa only [Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow,
          Bool.or_eq_true, decide_eq_true_eq, Nat.mul_right_inj (by decide : 12 ≠ 0)] using he
      hh.elim (fun e => List.mem_cons.mpr (.inl e.symm))
        (fun ht => List.mem_cons.mpr (.inr (marked i xs ht)))

def covers (b : Block) (xs : List ℕ) : Bool :=
  let O := ones 12 b.n
  Nat.beq ((flags b ||| markers xs) &&& O) O

theorem covered {b : Block} {xs : List ℕ} (h : covers b xs = true)
    (i : ℕ) (hi : i < b.n) (ht : tag b i = 11) : i ∈ xs :=
  let hm : (ones 12 b.n).testBit (12*i) = true :=
    let he : slot 12 (ones 12 b.n) i = 1 := by simpa using ones_slot b.n 1 i (by decide) hi
    by simpa only [he,zero_add,Nat.testBit_one_zero] using
      (bit_slot (ones 12 b.n) i 0 (by decide)).symm
  let hh : (flags b ||| markers xs) &&& ones 12 b.n = ones 12 b.n := Nat.beq_eq.mp h
  marked i xs (by simpa only [Nat.testBit_or,Nat.testBit_and,flag_false b i hi ht,hm,
    Bool.false_or,Bool.and_true] using congrArg (fun n => Nat.testBit n (12*i)) hh)

end
end Thomson18.FactorReplay

