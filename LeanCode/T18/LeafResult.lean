import T18.LeafEnergy

/-! Given a catalog proof and a box encoding, each successful packed
check supplies a degree-six integer witness for this exact chord box. -/
namespace Thomson18.Leaf
open CAP
open Ordered (Pair pos)
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

abbrev Cat := ℕ → ℕ → ℕ

def Tables (cat : Cat) (types : ℕ) (g : Ordered.D6.Grid) : Prop :=
  ∀ p : Pair, ∃ B, ValidTable (cat (slot 8 types p.val)) (g p) B

def bounds (pb i : ℕ) : ℕ × ℕ :=
  (slot 6 pb (Nat.mul 2 i), slot 6 pb (Nat.add (Nat.mul 2 i) 1))

def Encodes (pb : ℕ) (b : Tree.Box) : Prop :=
  ∀ p : Pair, b p.val = bounds pb p.val

def part (cat : Cat) (types pb hints n : ℕ) : ℕ → ℕ :=
  pair cat types pb hints (G n 0) (G n 1) (G n 2) (G n 3) (G n 4) (G n 5)

theorem force_pair {α : Type} (x y : ℕ) (h : ℕ → ℕ → α) :
    (frcN x fun a => frcN y fun b => h a b) = h x y := rfl

theorem raw_pair (cat : Cat) (types pb hints a b c d e f i : ℕ) :
    pair cat types pb hints a b c d e f i =
      let u := slot 9 address i
      amount (cat (slot 8 types i)) (slot 40 a u) (slot 40 b u) (slot 40 c u)
        (slot 40 d u) (slot 40 e u) (slot 40 f u)
        (bounds pb i).1 (bounds pb i).2 (slot 9 hints i) :=
  force_pair (slot 9 address i) (slot 8 types i) fun u t =>
    amount (cat t) (slot 40 a u) (slot 40 b u) (slot 40 c u)
      (slot 40 d u) (slot 40 e u) (slot 40 f u)
      (bounds pb i).1 (bounds pb i).2 (slot 9 hints i)

theorem peel (cat : Cat) (types pb hints n : ℕ) (i j : Label) (hij : i < j) :
    let p := pos i j
    let v := gAt n i j
    part cat types pb hints n p.val =
      amount (cat (slot 8 types p.val)) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
        (bounds pb p.val).1 (bounds pb p.val).2 (slot 9 hints p.val) := by
  simp only [part,raw_pair,address_ok i j hij]
  rfl

theorem pair_sound {cat : Cat} {types pb hints n : ℕ}
    {g : Ordered.D6.Grid} {b : Tree.Box}
    (ht : Tables cat types g) (hb : Encodes pb b)
    (h : ∀ p : Pair, part cat types pb hints n p.val < bad)
    (i j : Label) (hij : i < j) :
    Ordered.D6.Cell (g (pos i j)) (b (pos i j).val) (Ordered.D6.gram (F n) i j)
      (certificateValue (part cat types pb hints n) i j) :=
  let p := pos i j
  let ⟨_,tab⟩ := ht p
  let eq := peel cat types pb hints n i j hij
  have hr := cell_of_amount tab (eq.symm.trans_lt (h p))
  by
    rw [certificateValue, hb, eq, ← weights_G]
    exact hr

theorem force_total (a b c d e f : ℕ) (p : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    (frcN a fun r => frcN b fun s => frcN c fun t => frcN d fun u => frcN e fun v =>
      frcN f fun w => frcN (p r s t u v w) fun sum =>
        totalOK sum (s6 (diag r) (diag s) (diag t) (diag u) (diag v) (diag w))) =
      totalOK (p a b c d e f)
        (s6 (diag a) (diag b) (diag c) (diag d) (diag e) (diag f)) := rfl

theorem checkWith_eq (n : ℕ) (p : PairSum) :
    checkWith n p =
      totalOK (addUp 153 (p (G n 0) (G n 1) (G n 2) (G n 3) (G n 4) (G n 5)))
        (traceAll n) :=
  force_total (G n 0) (G n 1) (G n 2) (G n 3) (G n 4) (G n 5) (fun r s t u v w => addUp 153 (p r s t u v w))

theorem fast_sound {cat : Cat} {types pb hints n : ℕ}
    {g : Ordered.D6.Grid} {b : Tree.Box}
    (ht : Tables cat types g) (hb : Encodes pb b)
    (h : fast cat types pb hints n = true) : Ordered.D6.Numeric g b :=
  let hm := total_sound (n := n) (f := part cat types pb hints n)
    ((checkWith_eq n (pair cat types pb hints)).symm.trans h)
  ⟨F n, certificateValue (part cat types pb hints n), hm.2,
   pair_sound ht hb hm.1⟩

theorem check_sound {cat : Cat} {types pb w : ℕ}
    {g : Ordered.D6.Grid} {b : Tree.Box}
    (ht : Tables cat types g) (hb : Encodes pb b)
    (h : check cat types pb w = true) : Ordered.D6.Numeric g b :=
  fast_sound (n := expand (Nat.land w (mask 7200))) (hints := Nat.shiftRight w 7200) ht hb
    ((force_pair (expand (Nat.land w (mask 7200))) (Nat.shiftRight w 7200)
      (fun n h => fast cat types pb h n)).symm.trans h)

end
end Thomson18.Leaf

