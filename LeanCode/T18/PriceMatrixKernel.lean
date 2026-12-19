import T18.PriceLanes

/-! Pack 18 by 18 pair classes into 19-bit slots. Multiplying the two
copies of one row with strides 19 and 342 forms its entire outer product.
Adding a bias before the product also counts both individual degrees. -/
noncomputable section
namespace Thomson18.PriceMatrix
open CAP
open PriceCore (atRow code sumN)
open PriceLanes (fold thin)

def scatter (w x : Nat) :=
  Nat.land (Nat.mul x (ones (Nat.sub w 1) 18)) (ones w 18)

def outer (d x : Nat) :=
  Nat.mul (Nat.add (Nat.mul d (ones 342 18)) (scatter 342 x))
    (Nat.add (Nat.mul d (ones 19 18)) (scatter 19 x))

def tags (e z a b : Nat) :=
  Nat.add (Nat.mul e (scatter 19 a)) (Nat.mul z (scatter 19 b))

def matrix (d a : Nat) :=
  sumN 18 fun k =>
    frcN (atRow a k) fun x => outer d x

def flags (e z a q : Nat) :=
  sumN 18 fun k =>
    Nat.shiftLeft (tags e z (atRow a k) (atRow q k)) (Nat.mul 342 k)

def graph (g : Nat) := Wires.run code g

def build (d e z g : Nat) :=
  frcN (graph g) fun a =>
    frcN (Nat.shiftRight (fold (thin a) 18) 324) fun q =>
      Nat.add (matrix d a) (flags e z a q)

def table (g : Nat) := build 128 32 64 g
def pricing (g : Nat) := build 7 35 70 g

end Thomson18.PriceMatrix
