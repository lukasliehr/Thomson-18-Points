import CAP.Enum.ListSound
import CAPNumeral.Hex

/-! The reduced whole-graph scan. The graph word uses one 156-bit slot
per input record in source order. Each 12-bit tag is either a price
column (1 to 9), a factor (10 or 11), or 12 plus a root index.
The kernel checks every tag and compares all 156 bits for a referral. -/
noncomputable section
namespace Thomson18.Whole
open CAP.Enum

def unpack (data i : Nat) : Nat :=
  Nat.land (Nat.shiftRight data (Nat.mul 156 i)) (Nat.sub (Nat.shiftLeft 1 156) 1)

structure Block where
  n : Nat
  graphs : Nat
  tags : Nat

def key (b : Block) := unpack b.graphs
def tag (b : Block) (i : Nat) := Nat.land 4095 (Nat.shiftRight b.tags (Nat.mul 12 i))

def accepts (roots : Nat) (b : Block) (i : Nat) : Bool :=
  let t := tag b i
  if Nat.blt t 12 then Nat.blt 0 t else
    Nat.blt t 3515 && Nat.beq (key b i) (unpack roots (Nat.sub t 12))

def category (t : Nat) : Nat :=
  if Nat.blt t 10 then 1 else if Nat.beq t 10 then 2^32 else
    if Nat.beq t 11 then 2^64 else 2^96

def tally (b : Block) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k acc => Nat.add acc (category (tag b k)))

def ok (roots : Nat) (b : Block) : Bool :=
  Nat.ble b.n 4096 && allBelow (accepts roots b) b.n

def Totals (xs : List Block) (n : Nat) : Prop :=
  xs.foldr (fun b c => b.n + c) 0 = n

def counts (xs : List Block) : Nat :=
  xs.foldr (fun b c => tally b b.n + c) 0

def flat (roots : Nat) (b : Block) (i : Nat) : Prop :=
  let t := tag b i
  (1 ≤ t ∧ t ≤ 9) ∨ t = 10 ∨ t = 11 ∨ (t - 12 < 3503 ∧ key b i = unpack roots (t - 12))

theorem flat_of_ok {roots : Nat} {b : Block} (h : ok roots b = true) {i : Nat} (hi : i < b.n) :
    flat roots b i :=
  have ha := (allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp h).2 i hi
  if e : tag b i < 12 then
    have hpos : 0 < tag b i := by
      simpa only [accepts, Nat.blt_eq, e, if_true] using ha
    show (1 ≤ tag b i ∧ tag b i ≤ 9) ∨ tag b i = 10 ∨ tag b i = 11 ∨ _ from
      if z : tag b i ≤ 9 then .inl ⟨hpos,z⟩
      else if y : tag b i = 10 then .inr (.inl y)
      else .inr (.inr (.inl (by omega)))
  else
    have hh : tag b i < 3515 ∧ key b i = unpack roots (Nat.sub (tag b i) 12) := by
      simpa only [accepts, Nat.blt_eq, e, if_false, Bool.and_eq_true_iff, Nat.beq_eq] using ha
    Or.inr (Or.inr (Or.inr ⟨by omega, hh.2⟩))

theorem accept_append {roots : Nat} {xs ys : List Block}
    (hx : allList (ok roots) xs = true) (hy : allList (ok roots) ys = true) :
    allList (ok roots) (xs ++ ys) = true :=
  (allList_iff _ _).mpr fun b hb => (List.mem_append.mp hb).elim
    ((allList_iff _ _).mp hx b) ((allList_iff _ _).mp hy b)

end Thomson18.Whole
