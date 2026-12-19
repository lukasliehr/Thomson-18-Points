import T18.PriceMatrixKernel
noncomputable section
namespace Thomson18.PriceBatch
open CAP CAP.Enum Whole
open PriceCore (sumN col tableAt)
def degrees (g : Nat) :=
  frcN (PriceMatrix.graph g) fun a => allBelow (fun i => Nat.ble 4 (PriceCore.dv a i)) 18
def total (w M : Nat) :=
  sumN 18 fun j => sumN j fun i =>
    slot 72 w (Nat.sub (slot 19 M (Nat.add (Nat.mul 18 i) j)) 868)
def test (t g : Nat) :=
  let c := tableAt (col t).val
  degrees g &&
    frcN (PriceMatrix.pricing g) fun M =>
      frcN c.2 fun w => decide (0 ≤ c.1 + ((total w M : Int) - 153*2^71))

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
end Thomson18.PriceBatch
