import T18.PriceScan
import T18.PriceSweep

/-! Direct extraction of mask and sparse mask, followed by unsigned
price arithmetic. No second copy of a graph or of its sparse edges. -/
noncomputable section
namespace Thomson18.PriceScan.Fast
open CAP CAP.Enum Queue Whole Finset

def cnt (a i j : Nat) := frcN (Sweep.joint a i j) count18
def dv (a i : Nat) := count18 (Sweep.atRow a i)
def bit (a i j : Nat) := bits (Sweep.atRow a i) j

def index (a s i j : Nat) :=
  Nat.add (Nat.add (cnt a i j) (Nat.mul 7 (Nat.sub (Nat.add (dv a i) (dv a j)) 8)))
    (Nat.add (Nat.mul 35 (bit a i j)) (Nat.mul 70 (if Nat.ble 2 (cnt s i j) then 2 else 1)))

theorem masks_ok (g : Nat) :
    correct g ⟨Wires.run Wires.code g, Sweep.thin (Wires.run Wires.code g)⟩ = true :=
  by
    unfold correct allPairs allV
    rw [allBelow_iff]
    intro i _
    rw [allBelow_iff]
    intro j _
    simp only [Bool.and_eq_true_iff,beq_iff_eq, Sweep.thin_spec (Sweep.graph_symm g),
      Wires.unpacked, PriceScan.count_eq, and_self]

theorem bit_spec (a : Nat) (i j : Vertex) :
    bit a i.val j.val = if adjacent a i j then 1 else 0 :=
  (bits_as_if (neighbors a i) j.val).trans (if_congr (adjacent_iff a i j).symm rfl rfl)

theorem cnt_eq (a : Nat) (i j : Vertex) :
    cnt a i.val j.val = count a i j := rfl

theorem index_eq (a s : Nat) (i j : Vertex) :
    index a s i.val j.val = code ⟨a,s⟩ i j :=
  by
    simp only [index, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, cnt_eq,
      code, Prices.idx, bit_spec]
    rw [← Nat.add_assoc]
    rfl

def sumN (n : Nat) (f : Nat → Nat) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k t => Nat.add t (f k)) n

def points (w a s : Nat) := sumN 18 fun j =>
  sumN j fun i => slot 72 w (index a s i j)

def safe (c : Prices.Column) (g : Nat) :=
  frcN (Wires.run Wires.code g) fun a =>
    frcN (Sweep.thin a) fun s =>
      decide (0 ≤ c.base + ((points c.prices a s : ℤ) - 153 * 2^71))

theorem sumN_eq (f : Nat → Nat) : ∀ n, sumN n f = ∑ k ∈ range n, f k
  | 0 => by simp [sumN]
  | k+1 => (congrArg (· + f k) (sumN_eq f k)).trans (sum_range_succ f k).symm

theorem triangular (f : ℕ → ℕ → ℕ) :
    sumN 18 (fun j => sumN j fun i => f i j) =
    ∑ i : Vertex, ∑ j : Vertex, if i < j then f i.val j.val else 0 :=
  have h (j : Vertex) : sumN j.val (fun i => f i j.val) =
      ∑ i : Vertex, if i < j then f i.val j.val else 0 :=
    calc
      _ = ∑ i ∈ range j.val, f i j.val := sumN_eq _ _
      _ = ∑ i ∈ range 18, if i < j.val then f i j.val else 0 := by
        have hsub : (range 18).filter (fun i => i < j.val) = range j.val :=
          Finset.ext fun i => by simp only [mem_filter, mem_range]; have := j.isLt; omega
        rw [← sum_filter, hsub]
      _ = _ := (Fin.sum_univ_eq_sum_range
        (fun i => if i < j.val then f i j.val else 0) 18).symm
  calc
    _ = ∑ j : Vertex, sumN j.val (fun i => f i j.val) :=
      (sumN_eq _ _).trans (Fin.sum_univ_eq_sum_range (fun j => sumN j fun i => f i j) 18).symm
    _ = _ := (sum_congr rfl fun j _ => h j).trans sum_comm

private theorem count_const :
    (∑ i : Vertex, ∑ j : Vertex, if i < j then (1:ℕ) else 0) = 153 := by decide +kernel

theorem bias :
    (∑ i : Vertex, ∑ j : Vertex, if i < j then (2^71:ℤ) else 0) = 153*2^71 := by
  have h : (∑ i : Vertex, ∑ j : Vertex, if i < j then (1:ℤ) else 0) = 153 := by
    exact_mod_cast count_const
  simpa only [sum_mul,ite_mul,one_mul,zero_mul] using congrArg (· * (2^71:ℤ)) h

theorem points_eq (c : Prices.Column) (a s : ℕ) :
    (points c.prices a s : ℤ) - 153 * 2^71 =
      Zonal.pairs (fun i j => Prices.weight c (code ⟨a,s⟩ i j)) := by
  rw [points, triangular (fun i j => slot 72 c.prices (index a s i j)), ← bias]
  simp only [Zonal.pairs, Nat.cast_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    if h : i < j then by simp only [if_pos h, index_eq]; rfl
    else by simp [h]

theorem safe_sound {g : Nat} {j : Fin 9} (h : safe (Prices.columns j) g = true) :
    Cover.Priced true (graph g) :=
  let a := Wires.run Wires.code g
  let s := Sweep.thin a
  let c := Prices.columns j
  have hv : 0 ≤ c.base + ((points c.prices a s:ℤ) - 153*2^71) := of_decide_eq_true h
  have he := points_eq c a s
  have ex : code ⟨a,s⟩ = Cover.priceIndex true (graph g) := code_eq (masks_ok g)
  ⟨j, by rw [he, ex] at hv; exact hv⟩

def good (b : Block) (i : Nat) : Bool :=
  if want (tag b i) then safe (Prices.columns (col (tag b i))) (key b i) else true

def valid (b : Block) : Bool := allBelow (good b) b.n

theorem valid_sound {b : Block} (h : valid b = true) :
    ∀ i, i < b.n → 1 ≤ tag b i → tag b i ≤ 9 → Cover.Priced true (graph (key b i)) :=
  fun i hi h1 h2 =>
    have ht : want (tag b i) = true := Bool.and_eq_true_iff.mpr
      ⟨Nat.ble_eq.mpr h1,Nat.ble_eq.mpr h2⟩
    safe_sound (j := col (tag b i))
      (by simpa only [good, ht, if_true] using (allBelow_iff _ _).mp h i hi)

end Thomson18.PriceScan.Fast
