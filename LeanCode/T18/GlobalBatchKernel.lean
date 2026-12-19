import T18.GlobalFirst
import T18.QueueKernel
import T18.WholeKernel

/-! V04/V05 replay for nonnegative degree-five factors. Each graph is
tested against its actual contact classes. For c = 4 the wider c = 3
nonedge interval is legitimate, as verified in GlobalBatchSound. -/
noncomputable section
namespace Thomson18.Zonal.Lanes.Batch
open CAP Queue First

structure Rec where
  graph : ℕ
  adj : ℕ
  data : ℕ
  floors : ℕ

namespace Rec
variable (r : Rec)

def F : Factors :=
  fun k l i => (slot 16 r.data (k.val*162+l.val*18+i.val):ℤ)-32768
def m (i j : Label) : ℤ := slot 64 r.floors (i.val*18+j.val)
def box (i j : Label) : Fin 5 :=
  if adjacent r.adj i j then 0 else idx (min 3 (common r.adj i j) + 1)

def graphTest (i j : Label) : Bool :=
  (adjacent r.adj i j == edge r.graph i j) &&
  (if adjacent r.adj i j then common r.adj i j == 2 else if i = j then true else Nat.ble (common r.adj i j) 4)

def pairTest (i j : Label) : Bool :=
  if i < j then
    every (fun k => decide (0 ≤ gram r.F i j k)) &&
    Lanes.check (gram r.F i j) (r.m i j) (p (r.box i j)) (q (r.box i j))
  else true

def rawTotal : ℤ :=
  add (fun i : Label => add fun j : Label => if i < j then r.m i j else 0)
  - 2^26 * add (fun k : Order => add fun i : Label => gram r.F i i k)

def ok : Bool := (allPairs r.graphTest && every (fun i => every (r.pairTest i))) &&
  decide (120084467448 * 2^42 < r.rawTotal / 2^14 * 10^9)

theorem price_checked (h : r.ok = true) (i j : Label) : r.pairTest i j = true :=
  every_spec (every_spec (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2 i) j

theorem graph_checked (h : r.ok = true) (i j : Label) : r.graphTest i j = true :=
  allPairs_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1 i j

theorem accepted (h : r.ok = true) : accept (total r.F r.m) :=
  let e : r.rawTotal = total r.F r.m := by simp only [rawTotal, add_spec, gram_spec, total, pairs]
  e ▸ (show 120084467448 * 2^42 < r.rawTotal / 2^14 * 10^9 from of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)

theorem row_checked (hc : r.ok = true) (i j : Label) (hij : i < j) (v : Lanes.Row) :
    r.m i j ≤ score (fun k => ((r.F k).transpose * r.F k) i j)
      (fun k => val (p (r.box i j) k) v) (val (q (r.box i j)) v) :=
  let h := r.price_checked hc i j
  let h' := Bool.and_eq_true_iff.mp (show _ from (if_pos hij).symm.trans h)
  let hv := Bool.and_eq_true_iff.mp (every_spec valid (r.box i j))
  let hh := sound (fun k => of_decide_eq_true (every_spec h'.1 k))
      (every_spec hv.2) hv.1 h'.2 v
  by simpa only [gram_spec] using hh

end Rec

def validGroup (rs : List Rec) : Prop := ∀ r ∈ rs, r.ok = true

theorem group_single (r : Rec) (hr : r.ok = true) : validGroup [r] :=
  fun _ h => (List.mem_singleton.mp h).symm ▸ hr

theorem group_join {xs ys : List Rec} (hx : validGroup xs) (hy : validGroup ys) :
    validGroup (xs ++ ys) :=
  fun r hr => (List.mem_append.mp hr).elim (hx r) (hy r)

def hasFive (rs : List Rec) (b : Whole.Block) (i : ℕ) : Bool :=
  if Whole.tag b i == 10 then rs.any (fun r => r.graph == Whole.key b i) else true

def allFive (rs : List Rec) (b : Whole.Block) : Bool :=
  CAP.Enum.allBelow (hasFive rs b) b.n

theorem five_mem {rs : List Rec} {b : Whole.Block} (h : allFive rs b = true)
    (i : ℕ) (hi : i < b.n) (ht : Whole.tag b i = 10) :
    ∃ r ∈ rs, r.graph = Whole.key b i :=
  let he := (CAP.Enum.allBelow_iff _ _).mp h i hi
  by simpa only [hasFive, ht, beq_self_eq_true, if_true, List.any_eq_true, beq_iff_eq] using he

