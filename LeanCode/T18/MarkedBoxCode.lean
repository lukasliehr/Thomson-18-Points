import T18.MarkedCellBall
import T18.GraphBoundsRational

/-! Arithmetic-only implementation of the mixed part of the product test.
All signed entries come from the same packed triangular CAP blocks as
the geometric proof. No repeated root data are needed for this identity. -/
namespace Thomson18.Marked.Box12.Code
open Thomson18.Crossing
noncomputable section

def coeff (D : Endpoint) (k i j : ℕ) : ℤ :=
  (Cell.digit D k i j:ℤ) - 2^50
def gram (D : Endpoint) (k i j : ℕ) : ℤ :=
  if i = j then 2 * coeff D k i i
  else if i < j then coeff D k i j else coeff D k j i
def entry (D : Endpoint) (k i j : ℕ) := R.divide (R.int (gram D k i j)) (2^53)

def variableU (u : R) := R.divide (R.nat 250 * u + R.nat 32) 218
def cheb (u : R) : ℕ → R
  | 0 => R.nat 1
  | 1 => u
  | n+2 => R.nat 2 * u * cheb u (n+1) - cheb u n

def vec (k : ℕ) (u : R) (i : ℕ) :=
  if i < 13-k then cheb (variableU u) i else R.nat 0

def circle (u v w : R) : ℕ → R
  | 0 => R.nat 1
  | 1 => w - u*v
  | n+2 => R.nat 2*(w-u*v)*circle u v w (n+1) -
    (R.nat 1-u^2)*(R.nat 1-v^2)*circle u v w n

def form (D : Endpoint) (k : ℕ) (u v : R) :=
  let n := (params k).n
  R.sum (fun i => vec k u i * R.sum (fun j =>
    entry D k i j * vec k v j) n) n

def root (D : Endpoint) (u v w : R) :=
  R.sum (fun k => form D k u v * circle u v w k) 13

def dyad (z : ℤ) := R.divide (R.int z) (2^52)
def leg (D : Endpoint) (i : ℕ) := R.divide (R.nat (D.leg.getD i 0)) (2^52)
def force (D : Endpoint) (i : ℕ) := dyad (D.force.getD i 0)
def fixed (D : Endpoint) :=
  R.divide (R.nat D.bound) (2^52) + dyad D.tau +
    R.divide (R.nat 18 * R.sum (leg D) 12) 816

def mixed (D : Endpoint) :=
  let x := R.onevar 0
  let y := R.onevar 1
  let z := R.onevar 2
  (-(R.nat 2 * (root D x y z + root D x z y + root D y z x)) - fixed D)

def legP (u : R) : ℕ → R
  | 0 => R.nat 1
  | 1 => u
  | n+2 => R.divide (R.nat (2*n+3)*u*legP u (n+1)-R.nat (n+1)*legP u n) (n+2)
def legPoly (D : Endpoint) (u : R) :=
  R.sum (fun i => leg D i * legP u (i+1)) 12
def fPoly (D : Endpoint) (u : R) :=
  R.sum (fun i => force D i * cheb (variableU u) i) 12
def absF (D : Endpoint) :=
  R.sum (fun i => dyad |D.force.getD i 0|) 12
def sigma (D : Endpoint) (u : R) :=
  legPoly D u + root D u u (R.nat 1)
end
end Thomson18.Marked.Box12.Code

