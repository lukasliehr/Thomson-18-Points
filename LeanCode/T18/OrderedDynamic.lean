import T18.OrderedRows
import T18.LeafCatalog
import T18.LeafRunner
import T18.OrderedRegrid

/-! Exact and mixed grids for re-synthesized C11 trees. The six-degree
packed comparison can reuse either a C10 table or an independently
checked arbitrary-width table. All runs must enclose the original
product intervals and every pair is checked in the original labeling. -/
namespace Thomson18.Ordered.Dynamic
open CAP Leaf
open Regrid (rootBox)
noncomputable section

def columns (t : Fast.Tab) : Nat → Nat
  | 0 => t.c0
  | k+1 => t.col k

def line (l u k : Nat) : ℤ := Fast.knot l u k

theorem table {t : Fast.Tab} {w : Nat → Nat} {l u : Nat}
    (hc : catalogCheck w (columns t) = true) (hr : Fast.tableOK t l u = true) :
    ValidTable w (line l u) (readCols (columns t)) :=
  let h := Bool.and_eq_true_iff.mp hc
  let h0 := Bool.and_eq_true_iff.mp h.1
  have he : ∀ s, s < 32 → D6.Rows (line l u s) (line l u (s+1))
      (pCol (readCols (columns t)) s) (qCol (readCols (columns t)) s) :=
    fun s hs j =>
      have e : s*14 = 14*s := Nat.mul_comm _ _
      by simpa only [line, D6.Rows, pCol, qCol, readCols, columns, lookup, unpack, e,
        Fast.Tab.p, Fast.Tab.q, Fast.val] using Fast.table_sound hr s hs j
  have ok : Correct w (columns t) (line l u) :=
    ⟨fun k => match k with
      | none => h0.1
      | some i => (Bool.and_eq_true_iff.mp (Leaf.every_sound h.2 i)).1,
     of_decide_eq_true h0.2,
     fun i => of_decide_eq_true (Bool.and_eq_true_iff.mp (Leaf.every_sound h.2 i)).2,
     he⟩
  ok.valid

structure Catalog where
  col : Leaf.Cat
  cuts : Nat → Nat → ℤ
  valid : ∀ t, ∃ B, ValidTable (col t) (cuts t) B

def common : Catalog := ⟨Shared.cat, Shared.cuts, Shared.cells⟩

def Catalog.extend (z : Catalog) (r : Nat) {t : Fast.Tab} {w : Nat → Nat} {l u : Nat}
    (hc : catalogCheck w (columns t) = true) (hr : Fast.tableOK t l u = true) : Catalog where
  col i := if i = r then w else z.col i
  cuts i := if i = r then line l u else z.cuts i
  valid i :=
    if e : i = r then by simpa only [if_pos e] using
      (show ∃ B, ValidTable w (line l u) B from ⟨_,table hc hr⟩)
    else by simpa only [if_neg e] using z.valid i

abbrev Job := Leaf.Run.Job
def grades (D : Catalog) (j : Job) : D6.Grid := fun i => D.cuts (slot 8 j.types i.val)
def bounded (a : Stage) (c : Cut) (D : Catalog) (j : Job) (r : Nat) (p : Pair) :=
  let u := atCut a c p
  let b := Regrid.rootBox r p.val
  decide (grades D j p b.1 ≤ 32 * (floorD u.2 : ℤ)) &&
  decide (32 * ((floorD u.1:ℤ) + 1) ≤ grades D j p b.2)

def test (D : Catalog) (j : Job) (i : Nat) :=
  Leaf.Layout.thirty.check 540 D.col j.types (j.pb i) (j.w i)
def Range (D : Catalog) (j : Job) (n : Nat) := ∀ i, i < n → test D j i = true

theorem start (D : Catalog) (j : Job) : Range D j 0 := fun _ h => (Nat.not_lt_zero _ h).elim
theorem step {D : Catalog} {z : Job} {m n : Nat} (prev : Range D z m)
    (next : Enum.allBelow (fun j => test D z (m+j)) n = true) : Range D z (m+n) :=
  fun i hi =>
    if h : i < m then prev i h else
      have h' := (Enum.allBelow_iff _ _).mp next (i-m) (by omega)
      by simpa only [Nat.add_sub_of_le (le_of_not_gt h)] using h'

private theorem leScale {x y : ℤ} (h : x ≤ y) :
    (x:ℝ)/32000000000 ≤ (y:ℝ)/32000000000 :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num)

theorem intoGrid {a : Stage} {c : Cut} {D : Catalog} {job : Job} {root : Nat} {Y : Configuration}
    (hc : Ordered.every (bounded a c D job root) = true) (hy : Admissible Y)
    (h : Exceptional a c Y) :
    Tree.Contains (D6.realGrid (grades D job)) (Tree.chord Y) (rootBox root) :=
  fun p =>
    let u := atCut a c p
    let b := rootBox root p.val
    let hh := Bool.and_eq_true_iff.mp (Ordered.every_sound hc p)
    have lo : grades D job p b.1 ≤ 32 * (floorD u.2 : ℤ) := of_decide_eq_true hh.1
    have hi : 32 * ((floorD u.1:ℤ)+1) ≤ grades D job p b.2 := of_decide_eq_true hh.2
    have ll : D6.realGrid (grades D job) p b.1 ≤ gridPoint u 0 :=
      by simpa only [D6.realGrid, gridPoint, Nat.sub_zero, Nat.cast_zero,
        zero_mul, add_zero, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_ofNat]
        using leScale lo
    have hl : gridPoint u 32 ≤ D6.realGrid (grades D job) p b.2 :=
      by simpa only [D6.realGrid, gridPoint, Nat.sub_self, Nat.cast_zero,
        zero_mul, zero_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_ofNat,
        Int.cast_add, Int.cast_one] using leScale hi
    ⟨ll.trans (exceptional_chord hy h p).1, (exceptional_chord hy h p).2.trans hl⟩

theorem certified {a : Stage} {c : Cut} {D : Catalog} {job : Job} {root n t : Nat}
    (hc : Ordered.every (bounded a c D job root) = true)
    (hs : Tree.shape 96 n t (rootBox root) = true)
    (hb : Leaf.Block.audit job.pb n 96 n t root 0 = true)
    (hp : Range D job n) : Excluded a c :=
  have ht : Leaf.Tables D.col job.types (grades D job) :=
    fun p => D.valid (slot 8 job.types p.val)
  have hL : Tree.Leaves (fun _ b => D6.Numeric (grades D job) b) 96 n t (rootBox root) 0 :=
    Leaf.Block.audit_sound (P := fun _ b => D6.Numeric (grades D job) b)
      (fun j hj _ he =>
        Leaf.Layout.thirty.check_sound (entries := 540)
          (cat := D.col) (types := job.types) (g := grades D job)
          (pb := job.pb j) (w := job.w j) ht he (hp j hj))
      hb (fun _ => rfl)
  fun _ hy hx =>
    let ⟨_,_,hn,hd⟩ := Tree.reach hs hL (intoGrid (D := D) hc hy hx)
    D6.numerical_sound hn hy hd



#print axioms table
#print axioms certified
end
end Thomson18.Ordered.Dynamic

