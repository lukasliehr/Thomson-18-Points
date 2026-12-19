import T18.LeafCell
import CAP.Enum.ListSound

/-! The shared table is validated independently of all factor blocks.
A column packs 448 signed entries offset by 2^28 in 64-bit slots.
The rows of a chord segment are the 14 consecutive slots assigned to it. -/
namespace Thomson18.Leaf
open CAP Finset
noncomputable section
open Ordered.D6 (Rows)

def lookup : Key → ℕ
  | none => 0
  | some k => k.val+1

def readCols (c : ℕ → ℕ) : Coeff :=
  fun j k => unpack (c (lookup k)) j

def normCol (c : ℕ → ℕ) (k : Key) := unbias 448 (c (lookup k))

def constant (c : ℕ → ℕ) : ℤ :=
  2^62 * (ones 64 448 : ℤ) + ∑ k : Key, weight 0 0 0 0 0 0 k * normCol c k

def colOK (c : ℕ → ℕ) : Prop :=
  ∀ k : Key, columnOK 448 (c (lookup k)) = true

theorem col_eq {c : ℕ → ℕ} (hc : colOK c) (k : Key) :
    normCol c k = col 448 (readCols c) k :=
  column_sum (hc k)

structure Correct (W c : ℕ → ℕ) (g : ℕ → ℤ) : Prop where
  checked : colOK c
  base : (W 0:ℤ) ≡ constant c [ZMOD M]
  columns : ∀ i : Degree, (W (i.val+1):ℤ) ≡ normCol c (some i) [ZMOD M]
  rows : ∀ s, s < 32 → Rows (g s) (g (s+1)) (pCol (readCols c) s) (qCol (readCols c) s)

theorem Correct.valid {W c : ℕ → ℕ} {g : ℕ → ℤ} (h : Correct W c g) :
    ValidTable W g (readCols c) where
  small _ hj k := column_bound (h.checked k) hj
  base := by simpa only [constant, col_eq h.checked, combined] using h.base
  columns i := by simpa only [col_eq h.checked] using h.columns i
  rows := h.rows

open Ordered.D6 (den num J)

def atFin (n : ℕ) [NeZero n] (x : ℕ) : Fin n :=
  ⟨x % n, Nat.mod_lt _ (NeZero.pos _)⟩

def every {n : ℕ} [NeZero n] (f : Fin n → Bool) : Bool :=
  CAP.Enum.allBelow (fun i => f (atFin n i)) n

theorem every_sound {n : ℕ} [NeZero n] {f : Fin n → Bool}
    (h : every f = true) (i : Fin n) : f i = true :=
  by simpa [atFin, Nat.mod_eq_of_lt i.isLt] using (CAP.Enum.allBelow_iff _ _).mp h i i.isLt

def catalogCheck (W c : ℕ → ℕ) : Bool :=
  columnOK 448 (c 0) &&
  decide ((W 0:ℤ) % M = constant c % M) &&
  every (fun i : Degree => columnOK 448 (c (i.val+1)) &&
    decide ((W (i.val+1):ℤ) % M = normCol c (some i) % M))

def rowCheck (c : ℕ → ℕ) (g : ℕ → ℤ) (s : Fin 32) (j : J) : Bool :=
  let a := g s.val
  let b := g (s.val+1)
  let d := den a b j
  decide (0 < d) && decide (qCol (readCols c) s.val j * d ≤ 2^26 * num a b 0 j) &&
  every fun i : Degree =>
    let u := 2^26 * num a b (i.val+1) j
    let p := pCol (readCols c) s.val j i
    decide (p * d ≤ u) && decide (u ≤ (p+1)*d)

def checkRows (c : ℕ → ℕ) (g : ℕ → ℤ) : Bool :=
  every (fun s => every (rowCheck c g s))

theorem rowCheck_sound {c : ℕ → ℕ} {g : ℕ → ℤ} (h : checkRows c g = true)
    (s : ℕ) (hs : s < 32) :
    Rows (g s) (g (s+1)) (pCol (readCols c) s) (qCol (readCols c) s) :=
  fun j =>
    let h0 := Bool.and_eq_true_iff.mp (every_sound (every_sound h ⟨s,hs⟩) j)
    ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h0.1).1,
     of_decide_eq_true (Bool.and_eq_true_iff.mp h0.1).2,
     fun i =>
       let h1 := Bool.and_eq_true_iff.mp (every_sound h0.2 i)
       ⟨of_decide_eq_true h1.1, of_decide_eq_true h1.2⟩⟩

theorem table_sound {W c : ℕ → ℕ} {g : ℕ → ℤ}
    (hc : catalogCheck W c = true) (hr : checkRows c g = true) :
    ValidTable W g (readCols c) :=
  let h := Bool.and_eq_true_iff.mp hc
  let h0 := Bool.and_eq_true_iff.mp h.1
  let valid : Correct W c g :=
    ⟨fun k => match k with
      | none => h0.1
      | some i => (Bool.and_eq_true_iff.mp (every_sound h.2 i)).1,
     of_decide_eq_true h0.2,
     fun i => of_decide_eq_true (Bool.and_eq_true_iff.mp (every_sound h.2 i)).2,
     rowCheck_sound hr⟩
  valid.valid

end
end Thomson18.Leaf

