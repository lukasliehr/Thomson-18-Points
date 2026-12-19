import T18.PriceCore
/-! Whole-matrix sweep. Each column selected at stride 18 broadcasts the
adjacency of one vertex to all its neighbours simultaneously. -/
noncomputable section
namespace Thomson18.PriceLanes
open CAP CAP.Enum Whole
open PriceCore (atRow points tableAt col code)

def lanes : Nat := 0x40001000040001000040001000040001000040001000040001000040001000040001000040001
def keep : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def broadcast (a k : Nat) :=
  Nat.mul (atRow a k) (Nat.land lanes (Nat.shiftRight a k))
def extend (x y : Nat) :=
  Nat.lor (Nat.lor x y) (Nat.shiftLeft (Nat.land x y) 324)
def fold (a : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k s =>
    frcN s fun x => frcN (broadcast a k) fun y => extend x y)
def thin (a : Nat) :=
  Nat.land (Nat.land keep a) (Nat.xor keep (Nat.shiftRight (fold a 18) 324))
def test (t g : Nat) :=
  let c := tableAt (col t).val
  frcN (Wires.run code g) fun a =>
    frcN (thin a) fun s =>
      decide (0 ≤ c.1 + ((points c.2 a s : Int) - 153 * 2^71))

def good (b : Block) (i : Nat) : Bool :=
  let t := tag b i
  if Nat.ble 1 t && Nat.ble t 9 then test t (key b i) else true

def span (b : Block) (start n : Nat) :=
  allBelow (fun i => good b (Nat.add start i)) n

def Segment (b : Block) (start n : Nat) := ∀ i, start ≤ i → i < start+n → good b i = true

theorem from_span {b : Block} {start n : Nat} (h : span b start n = true) :
    Segment b start n := fun i hi hu =>
  have e : Nat.add start (i-start) = i := Nat.add_sub_of_le hi
  e ▸ (allBelow_iff _ _).mp h (i-start) (by omega)

theorem together {b : Block} {s n m : Nat} (l : Segment b s n)
    (r : Segment b (s+n) m) : Segment b s (n+m) :=
  fun i hi he => if e : i < s+n then l i hi e else r i (by omega) (by omega)

def Group (bs : List Block) : Prop := ∀ b ∈ bs, Segment b 0 b.n

theorem join {xs ys : List Block} (hx : Group xs) (hy : Group ys) :
    Group (xs ++ ys) := fun b hb => (List.mem_append.mp hb).elim (hx b) (hy b)

theorem push {b : Block} {bs : List Block} (h : Segment b 0 b.n) (hs : Group bs) :
    Group (b::bs) := fun x hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ h) (hs x)
end Thomson18.PriceLanes
