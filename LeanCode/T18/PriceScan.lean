import T18.PriceCount
import T18.GlobalPacked

/-! A compact certificate for each refined histogram exclusion.
Only the two adjacency masks are supplied. Both masks are checked against
the 156-bit key, then all 153 prices are recomputed. -/
noncomputable section
namespace Thomson18.PriceScan
open CAP CAP.Enum Queue Whole Finset

structure Masks where
  full : Nat
  thin : Nat

def correct (g : Nat) (m : Masks) : Bool :=
  allPairs fun i j =>
    let e := adjacent m.full i j
    (e == edge g i j) &&
    (adjacent m.thin i j == (e && Nat.ble (count m.full i j) 1))

def code (m : Masks) (i j : Vertex) : Nat :=
  Prices.idx (if adjacent m.full i j then 1 else 0)
    (Nat.add (deg m.full i) (deg m.full j)) (count m.full i j)
    (if Nat.ble 2 (count m.thin i j) then 2 else 1)

def graph (g : Nat) : Cover.Graph := fun i j => edge g i j = true

theorem full_eq {g : Nat} {m : Masks} (h : correct g m = true) :
    (fun i j => adjacent m.full i j = true) = graph g :=
  funext fun i => funext fun j =>
    congrArg (· = true) (eq_of_beq (Bool.and_eq_true_iff.mp (allPairs_sound h i j)).1)

theorem thin_eq {g : Nat} {m : Masks} (h : correct g m = true) :
    (fun i j => adjacent m.thin i j = true) = Cover.sparse (graph g) :=
  funext fun i => funext fun j =>
    have e : adjacent m.thin i j = (adjacent m.full i j && Nat.ble (count m.full i j) 1) :=
      eq_of_beq (Bool.and_eq_true_iff.mp (allPairs_sound h i j)).2
    by rw [e, Bool.and_eq_true, Nat.ble_eq, count_card, Cover.sparse, ← full_eq h]

open scoped Classical in
theorem code_eq {g : Nat} {m : Masks} (h : correct g m = true) :
    code m = Cover.priceIndex true (graph g) :=
  funext fun i => funext fun j =>
    have he : (adjacent m.full i j = true) = graph g i j :=
      congrFun (congrFun (full_eq h) i) j
    have hi : (if adjacent m.full i j then 1 else 0 : Nat) = (if graph g i j then 1 else 0) :=
      if_congr he.to_iff rfl rfl
    by simp only [code, Cover.priceIndex, Nat.ble_eq, hi, deg_eq, count_card,
      full_eq h, thin_eq h, if_true] <;> rfl

open Zonal.Lanes

def value (c : Prices.Column) (m : Masks) : ℤ :=
  c.base + add fun i : Vertex => add fun j : Vertex =>
    if i < j then Prices.weight c (code m i j) else 0

theorem value_eq {g : Nat} {m : Masks} (h : correct g m = true) (c : Prices.Column) :
    value c m = Prices.score c (Cover.priceIndex true (graph g)) := by
  simp only [value, add_spec, Prices.score, Zonal.pairs, code_eq h]

def col (t : Nat) : Fin 9 := ⟨(t-1)%9, Nat.mod_lt _ (by decide)⟩

def pass (g t : Nat) (m : Masks) : Bool :=
  correct g m && decide (0 ≤ value (Prices.columns (col t)) m)

theorem pass_sound {g t : Nat} {m : Masks} (h : pass g t m = true) :
    Cover.Priced true (graph g) :=
  have hh := Bool.and_eq_true_iff.mp h
  ⟨col t, (of_decide_eq_true hh.2).trans_eq (value_eq hh.1 _)⟩

def want (t : Nat) := Nat.ble 1 t && Nat.ble t 9

def scan (b : Block) : Nat → List Masks → Bool :=
  Nat.rec (motive := fun _ => List Masks → Bool) List.isEmpty
    (fun k ih ms =>
      if want (tag b k) then
        match ms with
        | [] => false
        | m::more => pass (key b k) (tag b k) m && ih more
      else ih ms)

theorem scan_sound {b : Block} : ∀ {n ms}, scan b n ms = true →
    ∀ i, i < n → 1 ≤ tag b i → tag b i ≤ 9 → Cover.Priced true (graph (key b i))
  | 0, _, _, i, hi, _, _ => False.elim (Nat.not_lt_zero i hi)
  | n+1, ms, h, i, hi, hl, hu =>
    if ht : want (tag b n) = true then
      match ms with
      | [] => by simp [scan, ht] at h
      | m :: tail =>
        have step : pass (key b n) (tag b n) m = true ∧ scan b n tail = true :=
          by simpa only [scan, ht, if_true, Bool.and_eq_true_iff] using h
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
          (fun hi' => scan_sound step.2 i hi' hl hu)
          (fun eq => eq.symm ▸ pass_sound step.1)
    else
      have step : scan b n ms = true := by simpa only [scan, if_neg ht] using h
      have hn : i ≠ n := fun e => ht (e ▸ Bool.and_eq_true_iff.mpr
        ⟨Nat.ble_eq.mpr hl,Nat.ble_eq.mpr hu⟩ : want (tag b n) = true)
      scan_sound step i (by omega) hl hu


def batch : List Block → List (List Masks) → Bool :=
  List.rec (motive := fun _ => List (List Masks) → Bool) List.isEmpty
    (fun b _ ih l => match l with
      | [] => false
      | h::r => scan b b.n h && ih r)

theorem sound : ∀ {xs ys}, batch xs ys = true → Cover.PriceAudit xs
  | [], _, _ => fun _ h => nomatch h
  | _::_, [], h => by cases h
  | x::xs, y::ys, h =>
    have hx : scan x x.n y = true ∧ batch xs ys = true := Bool.and_eq_true_iff.mp h
    fun b hb => (List.mem_cons.mp hb).elim
      (fun e => e.symm ▸ scan_sound hx.1)
      (fun he => sound hx.2 b he)

end Thomson18.PriceScan
