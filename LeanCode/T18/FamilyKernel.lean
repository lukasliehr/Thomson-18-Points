import T18.PriceMatrixKernel
import T18.FamilyMasks

/-! Fast graph admission. The low seven bits of each 19-bit slot select
one of the 15 interval classes or an invalid code. -/
noncomputable section
namespace Thomson18.Whole.Factor.FamilyCheck
open CAP CAP.Enum Queue

def mapWord : Nat := 0x22222222222222222222222222222210fffffffffffffffffffffffffedcba4322222222222222222222222222222210fffffffffffffffffffffffff9876543
def classify (u : Nat) := slot 4 mapWord (Nat.land u 127)
def code (T : Nat) (i j : Vertex) :=
  classify (slot 19 T (Nat.add (Nat.mul 18 i.val) j.val))

def allows (m : Nat → Nat) (T : Nat) (i j : Vertex) :=
  let c := code T i j
  Nat.blt c 15 && Nat.beq (bits (m (pairNo i j)) c) 1

def admitGraph (m : Nat → Nat) (g : Nat) :=
  frcN (PriceMatrix.table g) fun T =>
    allPairs fun i j => if i < j then allows m T i j else true

def accepted (m : Nat → Nat) (b : Block) (i : Nat) :=
  Nat.blt i b.n && (Nat.beq (tag b i) 10 && admitGraph m (key b i))

def setOf (b : Block) (ix : List Nat) := ix.map (fun i => key b i)
end Thomson18.Whole.Factor.FamilyCheck
