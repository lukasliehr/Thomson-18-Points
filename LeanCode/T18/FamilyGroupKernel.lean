import T18.FamilyColumns
import T18.FamilyArithmeticCore

/-! Arithmetic-only input for graph families. No matrix or price lookup is
repeated over the graph members. Each graph still has to match its own
checked masks and its tag in the archived block. -/
noncomputable section
namespace Thomson18.Whole.Factor.FamilyGroup
open CAP CAP.Enum Queue FamilyCheck.Parallel
set_option Elab.async false

structure Record where
  block : Block
  indices : List Nat
  requests : Nat
  columns : Nat → Nat
  witness : Nat
  prices : Nat

def masks (w : Nat) := slot 15 w

def indexed (m : Nat) (cols : Nat → Nat) (i j : Vertex) :=
  let q := position i j
  if i < j then Nat.beq (bits triangle q) 1 &&
    allBelow (fun k => if Nat.beq (bits (cols k) q) 1 then
      Nat.blt k 15 && Nat.beq (bits (masks m (pairNo i j)) k) 1
      else true) 16
  else true

def selects (cols : Nat → Nat) (g : Nat) :=
  frcN (PriceMatrix.table g) fun T => Nat.beq (Nat.land triangle (circuit T cols)) triangle

def checkAt (b : Block) (cols : Nat → Nat) (i : Nat) :=
  Nat.blt i b.n && (Nat.beq (tag b i) 10 && selects cols (key b i))

def scanned (b : Block) (cols : Nat → Nat) (idx : List Nat) :=
  ∀ i ∈ idx, checkAt b cols i = true

theorem concat {b : Block} {cols : Nat → Nat} {a c : List Nat} (h : scanned b cols a)
    (j : scanned b cols c) : scanned b cols (a ++ c) :=
  fun i hi => (List.mem_append.mp hi).elim (h i) (j i)
theorem part {b : Block} {cols : Nat → Nat} {a : List Nat}
    (h : allList (checkAt b cols) a = true) : scanned b cols a :=
  (allList_iff _ _).mp h

structure Verified (r : Record) : Prop where
  arithmetic : FamilyArithmetic.Core.passed (masks r.requests) r.witness r.prices = true
  columns_ok : allPairs (indexed r.requests r.columns) = true
  eligible : scanned r.block r.columns r.indices

def Record.keys (r : Record) := r.indices.map (fun i => key r.block i)

def Valid (xs : List Record) := ∀ r ∈ xs, Verified r
theorem cons {r : Record} {rs : List Record} (h : Verified r) (rest : Valid rs) : Valid (r::rs) :=
  fun c hc => (List.mem_cons.mp hc).elim (fun e => e.symm ▸ h) (rest c)
end Thomson18.Whole.Factor.FamilyGroup
