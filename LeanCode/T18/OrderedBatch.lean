import T18.LeafLite
import T18.OrderedChecks
import T18.TreeKernel

/-! Kernel-only arithmetic for groups of short ordered exceptions.
The pair grid is computed from the packed table endpoints. Each run is
checked on the entire plain rectangle, with no order assumptions. -/
namespace Thomson18.Ordered.Lite
noncomputable section
open CAP

structure Bank where
  words : Nat → Nat → Nat
  lo : Nat → Nat
  hi : Nat → Nat

structure Record where
  a : Stage
  c : Cut
  original : Bool
  n : Nat
  t : Nat
  job : Leaf.Lite.Job

def Record.interval (r : Record) (i : Pair) : Nat × Nat :=
  let u := entry r.a.start i
  if i = r.c.p then
    if high r.c then (threshold r.c, u.2) else (u.1, threshold r.c)
  else u

def rad (x : Nat) := Nat.sub 4000000000000000000 (Nat.mul 2000000000 x)
def tableId (r : Record) (p : Pair) := slot 8 r.job.types p.val

/-- Avoid reducing Nat.sqrt on thousands of repeated intervals. -/
def point (d : Bank) (r : Record) (p : Pair) : Bool :=
  let u := r.interval p
  let k := tableId r p
  let x := d.lo k
  let y := d.hi k
  Nat.ble (Nat.mul x x) (rad u.2) && Nat.blt (rad u.1) (Nat.mul y y)

def roots (d : Bank) (r : Record) : Bool :=
  every (point d r) && (Tree.shape 96 r.n r.t Tree.full &&
    Leaf.Lite.audit r.job.pb r.n 96 r.n r.t Leaf.Lite.initial 0)

def numeric (d : Bank) (r : Record) (j : Nat) : Bool :=
  if r.original then Leaf.check d.words r.job.types (r.job.pb j) (r.job.w j)
  else Leaf.Lite.check 540 d.words r.job.types (r.job.pb j) (r.job.w j)

def Range (d : Bank) (r : Record) (n : Nat) : Prop :=
  ∀ j, j < n → numeric d r j = true

theorem start (d : Bank) (r : Record) : Range d r 0 :=
  fun _ h => (Nat.not_lt_zero _ h).elim

theorem step {d : Bank} {r : Record} {m n : Nat} (h : Range d r m)
    (v : Enum.allBelow (fun i => numeric d r (m+i)) n = true) : Range d r (m+n) :=
  fun j hj =>
    if hm : j < m then h j hm else
      have h' := (Enum.allBelow_iff _ _).mp v (j-m) (by omega)
      by simpa only [Nat.add_sub_of_le (Nat.le_of_not_lt hm)] using h'

def Paid (d : Bank) (r : Record) : Prop := roots d r = true ∧ Range d r r.n
def All (d : Bank) (rs : List Record) : Prop := ∀ r ∈ rs, Paid d r

theorem cons {d : Bank} {r : Record} {rs : List Record} (h : Paid d r) (hs : All d rs) :
    All d (r :: rs) :=
  fun q hq => (List.mem_cons.mp hq).elim (fun e => e.symm ▸ h) (hs q)

theorem append {d : Bank} {xs ys : List Record} (x : All d xs) (y : All d ys) :
    All d (xs ++ ys) := fun q hq => (List.mem_append.mp hq).elim (x q) (y q)

end
end Thomson18.Ordered.Lite
