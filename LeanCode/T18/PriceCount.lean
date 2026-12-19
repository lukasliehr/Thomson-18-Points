import T18.MapCover

/-! Turn histogram comparisons into closed natural-number checks.
The 512-entry table provides the counts for two halves of an 18-bit word. -/
noncomputable section
namespace Thomson18.PriceScan
open Queue CAP CAP.Enum Finset

def table : Nat := 0x98878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
def low9 (n : Nat) := Nat.land n 511
def high9 (n : Nat) := Nat.land (Nat.shiftRight n 9) 511
def count18 (n : Nat) := Nat.add (slot 4 table (low9 n)) (slot 4 table (high9 n))

set_option maxRecDepth 4096 in
theorem table_ok : allBelow (fun n => Nat.beq (slot 4 table n) (pop n 9)) 512 = true :=
  by decide +kernel

theorem pop9 (m : ℕ) : slot 4 table (Nat.land m 511) = pop m 9 :=
  have hm : Nat.land m 511 = m % 512 :=
    show m &&& (2^9 - 1) = m % 2^9 from Nat.and_two_pow_sub_one_eq_mod _ _
  have he : slot 4 table (m % 512) = pop (m % 512) 9 :=
    Nat.beq_eq.mp ((allBelow_iff _ _).mp table_ok _ (Nat.mod_lt m (by decide)))
  calc
    _ = pop (m % 512) 9 := (congrArg (slot 4 table) hm).trans he
    _ = pop m 9 := by
      simp only [pop_sum]
      exact sum_congr rfl fun k hk => by
        simp only [bits_as_if, show (512:ℕ) = 2^9 by decide,
          Nat.testBit_mod_two_pow, decide_eq_true (mem_range.mp hk), Bool.true_and]

theorem count_spec (m : ℕ) : count18 m = pop m 18 :=
  calc
    _ = pop m 9 + pop (m >>> 9) 9 := congrArg₂ Nat.add (pop9 m) (pop9 (m >>> 9))
    _ = _ := by
      simp only [pop_sum, show (18:ℕ) = 9+9 by decide, sum_range_add,
        bits_as_if, Nat.testBit_shiftRight]

def count (a : Nat) (i j : Vertex) :=
  count18 (Nat.land (neighbors a i) (neighbors a j))

def deg (a : Nat) (i : Vertex) := count18 (neighbors a i)

theorem count_eq (a : Nat) (i j : Vertex) : count a i j = common a i j := count_spec _

theorem deg_eq (a : Nat) (i : Vertex) :
    deg a i = Cover.deg (fun i j => adjacent a i j = true) i :=
  (count_spec _).trans ((degree_card a i).trans
    (congrArg Finset.card <| Finset.ext fun k => by simp [Cover.deg]))

theorem count_card (a : Nat) (i j : Vertex) :
    count a i j = Cover.joint (fun i j => adjacent a i j = true) i j :=
  (count_eq a i j).trans ((common_card a i j).trans
    (congrArg Finset.card <| Finset.ext fun k => by simp [Cover.joint]))

end Thomson18.PriceScan
