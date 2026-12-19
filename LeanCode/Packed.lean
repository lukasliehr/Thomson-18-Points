import Std

namespace Thomson18.Packed

/-- A masked word supplies one lower-bound check per selected row. -/
theorem highBit (p m i : Nat) (ok : (p &&& m) = m)
    (hm : m.testBit (63 + 64*i) = true) :
    2^63 ≤ p / 2^(64*i) % 2^64 := by
  have h := congrArg (fun v : Nat => v.testBit (63 + 64*i)) ok
  simp only [Nat.testBit_and, hm, Bool.and_true, Nat.testBit_add p 63 (64*i)] at h
  have he : (p / 2^(64*i) % 2^64).testBit 63 = true := (Nat.testBit_mod_two_pow _ 64 63).trans h
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at he
  omega

def pack : List Nat → Nat
  | [] => 0
  | a :: as => a + 2^64 * pack as

theorem pack_get (xs : List Nat) (h : ∀ x ∈ xs, x < 2^64)
    (i : Nat) (hi : i < xs.length) :
    pack xs / 2^(64*i) % 2^64 = xs[i] := by
  induction xs generalizing i
  case nil => simp at hi
  case cons a t ih =>
    cases i
    case zero => simp [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h a (by simp))]
    case succ i =>
      rw [pack, Nat.mul_succ, Nat.add_comm (64*i), Nat.pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (h a (by simp)), Nat.zero_add,
        ih (fun x hx => h x (List.mem_cons_of_mem a hx)) i (by simpa using hi), List.getElem_cons_succ]

/-- If a dot product in lane i was encoded as 2^63 + v - b, the mask
    proves the proposed integer lower bound b for that lane. -/
theorem row_bound (xs : List Nat) (h : ∀ x ∈ xs, x < 2^64)
    (m i : Nat) (hi : i < xs.length) (b v : Int)
    (enc : (xs[i] : Int) = 2^63 + v - b)
    (hm : m.testBit (63 + 64*i) = true) (ok : (pack xs &&& m) = m) :
    b ≤ v := by
  have htop := (pack_get xs h i hi) ▸ highBit (pack xs) m i ok hm
  omega

/-- Generate one more packed column by scalar multiplication and addition.
    This equality is exact before imposing lane width bounds. -/
theorem pack_axpy {α : Type} (xs : List α) (a b : α → Nat) (k : Nat) :
    pack (xs.map (fun x => k * a x + b x)) =
      k * pack (xs.map a) + pack (xs.map b) := by
  induction xs
  case nil => simp [pack]
  case cons x ys ih =>
    simp only [List.map_cons, pack, ih, Nat.mul_add]
    ac_rfl

end Thomson18.Packed
