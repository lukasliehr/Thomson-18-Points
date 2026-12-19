import T18.PermKernel
import T18.FamilyColumns

/-! One relabelled graph and one packed table lookup per tag-10 record.
The arithmetic input has an anchor per pair and a class-specific nonnegative
increment in units of 2^39. Its rounding direction is checked in Lean. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector
open CAP CAP.Enum Queue FamilyArithmetic
open FamilyCheck.Parallel (triangle mux circuit)
set_option Elab.async false

def swapWord (x d m : Nat) : Nat :=
  let z := Nat.land (Nat.xor x (Nat.shiftRight x d)) m
  Nat.xor x (Nat.xor z (Nat.shiftLeft z d))

def stretch (m : Nat) := Nat.land (Nat.mul m (ones 17 18)) (ones 18 18)

def stage (x d m : Nat) :=
  swapWord (swapWord x d (Nat.mul m (ones 18 18))) (Nat.mul 18 d)
    (Nat.mul (Nat.sub (Nat.shiftLeft 1 18) 1) (stretch m))

def switches := [1,2,4,8,16,8,4,2,1]

def route : List Nat → Nat → Nat → Nat
  | [], _, x => x
  | d::l, p, x => frcN (stage x d (Nat.land 131071 p)) (route l (Nat.shiftRight p 17))

def validMask (d m : Nat) := Nat.blt (Nat.shiftLeft m d) 262144 &&
  Nat.beq (Nat.land (Nat.shiftLeft m d) m) 0

def passes : List Nat → Nat → Bool
  | [], _ => true
  | d::l, p => validMask d (Nat.land 131071 p) && passes l (Nat.shiftRight p 17)



def flags (x : Nat) := Nat.mul (Nat.land triangle x) 524287

def pick (X : Nat) (u : Nat → Nat) :=
  let b := Nat.shiftRight X
  let big := Nat.lor (b 3) (b 4)
  let c := Nat.lor (b 1) (Nat.lor (b 2) big)
  let edge := mux (flags c) (u 2) (mux (flags X) (u 1) (u 0))
  let thin := fun k => mux (flags (b 6)) (u (k+5)) (u k)
  let n0 := mux (flags X) (u 4) (u 3)
  let n1 := mux (flags X) (thin 6) (thin 5)
  let n2 := mux (flags X) (thin 8) (thin 7)
  let n3 := mux (flags X) (u 15) (thin 9)
  mux (flags (b 5)) edge (mux (flags big) (u 15)
    (mux (flags (b 2)) (mux (flags (b 1)) n3 n2) (mux (flags (b 1)) n1 n0)))

def allowed (c : Nat) := if Nat.blt c 15 then triangle else 0

def evenMask := Nat.mul 524287 (ones 38 162)

def total (x : Nat) :=
  Nat.mod (Nat.add (Nat.land x evenMask) (Nat.land (Nat.shiftRight x 19) evenMask)) 274877906943

def wires (g k r : Nat) :=
  passes switches r && Nat.beq (route switches r (PriceMatrix.graph g)) (PriceMatrix.graph k)


def addr (i j : Vertex) := Nat.add (Nat.mul 18 i.val) j.val
def bitPrice (V : Nat → Nat) (c : Nat) (i j : Vertex) := slot 19 (V c) (addr i j)

def floorPrice (L : Nat) (i j : Vertex) := slot 64 L (pairNo i j)

def rounded (B V : Nat → Nat) (L : Nat) :=
  allPairs fun i j => if i < j then
    allBelow (fun c =>
      Nat.ble (Nat.add (floorPrice L i j) (Nat.shiftLeft (bitPrice V c i j) 39))
        (slot 64 (B c) (pairNo i j))) 15
  else true

def restricted (x : Nat) := Nat.land x (Nat.mul 524287 triangle)

def amount (V : Nat → Nat) (base t T : Nat) :=
  Nat.beq (Nat.land triangle (circuit T allowed)) triangle &&
  frcN (pick T V) fun x =>
    Kron.above (Nat.add base (Nat.shiftLeft (total (restricted x)) 39)) t

def image (x : Nat) := Nat.land x (mask 156)
def ticket (x : Nat) := Nat.land (Nat.shiftRight x 156) (mask 153)
def position (x : Nat) := Nat.shiftRight x 309

def shot (b : Block) (V : Nat → Nat) (base t x : Nat) :=
  frcN (position x) fun n =>
  frcN (image x) fun k =>
  frcN (ticket x) fun r =>
    Nat.blt n b.n && Nat.beq (tag b n) 10 &&
    wires (key b n) k r &&
    frcN (PriceMatrix.table k) (amount V base t)

theorem append {f : Nat → Bool} {xs ys : List Nat}
    (h : allList f xs = true) (g : allList f ys = true) :
    allList f (xs ++ ys) = true :=
  (allList_iff _ _).mpr fun x hx =>
    (List.mem_append.mp hx).elim ((allList_iff _ _).mp h x) ((allList_iff _ _).mp g x)

end Thomson18.Whole.Factor.Permute.Vector
