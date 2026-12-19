import T18.LeafRank
import T18.LeafResult

/-! The six Legendre degrees admit independently chosen integer ranks.
The optional compact encoding transports only the indicated number of
16-bit entries. All proofs concern the decoded matrix witness itself. -/
namespace Thomson18.Leaf.Layout
open CAP Finset
open Ordered (Pair pos)
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def spreadN (m k x : Nat) :=
  frcN x fun r =>
    Nat.land (Nat.lor r (Nat.shiftLeft r (Nat.mul 24 k)))
      (Nat.mul (mask (Nat.mul 16 k)) (ones (Nat.mul 40 k) (Nat.div (Nat.add m k) k)))

/-- Input width at most 972 entries. Ten unpacking stages cover 1024. -/
def expandN (m x : Nat) :=
  spreadN m 1 (spreadN m 2 (spreadN m 4 (spreadN m 8 (spreadN m 16
    (spreadN m 32 (spreadN m 64 (spreadN m 128 (spreadN m 256 (spreadN m 512 x)))))))))

variable (l : Layout)
def checkWith (n : Nat) (p : PairSum) :=
  frcN (l.G n 0) fun a =>
  frcN (l.G n 1) fun b =>
  frcN (l.G n 2) fun c =>
  frcN (l.G n 3) fun d =>
  frcN (l.G n 4) fun e =>
  frcN (l.G n 5) fun f =>
    let tr := s6 (diag a) (diag b) (diag c) (diag d) (diag e) (diag f)
    frcN (addUp 153 (p a b c d e f)) fun sum => totalOK sum tr

def fast (cat : Cat) (types pb hints n : Nat) :=
  l.checkWith n (pair cat types pb hints)

def check (entries : Nat) (cat : Cat) (types pb w : Nat) : Bool :=
  let bits := Nat.mul 16 entries
  frcN (expandN (Nat.sub entries 1) (Nat.land w (mask bits))) fun n =>
    frcN (Nat.shiftRight w bits) fun h => l.fast cat types pb h n

theorem total_sound {f : ℕ → ℕ} {n : ℕ} (h : totalOK (addUp 153 f) (l.traceAll n) = true) :
    (∀ p : Pair, f p.val < bad) ∧ Zonal.accept (Zonal.total (l.F n) (certificateValue f)) :=
  let h' := Bool.and_eq_true_iff.mp h
  let hsum : addUp 153 f < bad := Nat.blt_eq.mp h'.1
  have htotal : Zonal.total (l.F n) (certificateValue f) =
      (addUp 153 f : ℤ) - 153 * priceOffset - 2^26 * l.traceZ n :=
    congrArg (· - 2^26 * l.traceZ n) (sum_value f)
  ⟨fun p => lt_of_le_of_lt ((single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr p.isLt)).trans_eq (addUp_eq 153 f).symm) hsum,
   htotal.symm ▸ total_lt (a := addUp 153 f) (Nat.blt_eq.mp h'.2) (l.traceAll_cast n)⟩

def gAt (n : ℕ) (i j : Label) (k : Degree) := slot 40 (l.G n k) (i.val + 19*j.val)

theorem weights_G (n : ℕ) (i j : Label) :
    let v := l.gAt n i j
    (fun k => weight (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (some k)) =
      Ordered.D6.gram (l.F n) i j :=
  weights_ext (l.gAt n i j) _ (fun k => l.getG n k i j)
def part (cat : Cat) (types pb hints n : ℕ) : ℕ → ℕ :=
  pair cat types pb hints (l.G n 0) (l.G n 1) (l.G n 2) (l.G n 3) (l.G n 4) (l.G n 5)

theorem peel (cat : Cat) (types pb hints n : ℕ) (i j : Label) (hij : i < j) :
    let p := pos i j
    let v := l.gAt n i j
    l.part cat types pb hints n p.val =
      amount (cat (slot 8 types p.val)) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
        (bounds pb p.val).1 (bounds pb p.val).2 (slot 9 hints p.val) := by
  simp only [part,raw_pair,address_ok i j hij]
  rfl

theorem pair_sound {cat : Cat} {types pb hints n : ℕ}
    {g : Ordered.D6.Grid} {b : Tree.Box}
    (ht : Tables cat types g) (hb : Encodes pb b)
    (h : ∀ p : Pair, l.part cat types pb hints n p.val < bad)
    (i j : Label) (hij : i < j) :
    Ordered.D6.Cell (g (pos i j)) (b (pos i j).val) (Ordered.D6.gram (l.F n) i j)
      (certificateValue (l.part cat types pb hints n) i j) :=
  let p := pos i j
  let ⟨_,tab⟩ := ht p
  let eq := l.peel cat types pb hints n i j hij
  have hr := cell_of_amount tab (eq.symm.trans_lt (h p))
  by
    rw [certificateValue, hb, eq, ← l.weights_G]
    exact hr

theorem checkWith_eq (n : ℕ) (p : PairSum) :
    l.checkWith n p =
      totalOK (addUp 153 (p (l.G n 0) (l.G n 1) (l.G n 2) (l.G n 3) (l.G n 4) (l.G n 5)))
        (l.traceAll n) :=
  force_total (l.G n 0) (l.G n 1) (l.G n 2) (l.G n 3) (l.G n 4) (l.G n 5) (fun r s t u v w => addUp 153 (p r s t u v w))

theorem fast_sound {cat : Cat} {types pb hints n : ℕ}
    {g : Ordered.D6.Grid} {b : Tree.Box}
    (ht : Tables cat types g) (hb : Encodes pb b)
    (h : l.fast cat types pb hints n = true) : Ordered.D6.Numeric g b :=
  let hm := l.total_sound (n := n) (f := l.part cat types pb hints n)
    ((l.checkWith_eq n (pair cat types pb hints)).symm.trans h)
  ⟨l.F n, certificateValue (l.part cat types pb hints n), hm.2,
   l.pair_sound ht hb hm.1⟩


theorem check_sound {entries : ℕ} {cat : Cat} {types pb w : ℕ}
    {g : Ordered.D6.Grid} {b : Tree.Box}
    (ht : Tables cat types g) (hb : Encodes pb b)
    (h : l.check entries cat types pb w = true) : Ordered.D6.Numeric g b :=
  l.fast_sound
    (n := expandN (Nat.sub entries 1) (Nat.land w (mask (Nat.mul 16 entries))))
    (hints := Nat.shiftRight w (Nat.mul 16 entries)) ht hb
    ((force_pair (expandN (Nat.sub entries 1) (Nat.land w (mask (Nat.mul 16 entries))))
        (Nat.shiftRight w (Nat.mul 16 entries)) (fun n h => l.fast cat types pb h n)).symm.trans h)

end
end Thomson18.Leaf.Layout

