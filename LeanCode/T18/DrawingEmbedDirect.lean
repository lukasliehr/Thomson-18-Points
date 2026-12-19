import T18.DrawingEmbedPacked

/-! One-pass comparison with a packed target graph. A single pass verifies
the permutation, all packed rows and columns and both pivot rows. Derived
from the T17 MapPrimitive and MapPrimitiveSound lemmas. The target comes
directly from the verified dictionary instead of repeating it in the code. -/

noncomputable section
open CAP CAP.Enum
open Thomson18.Queue (Vertex vertex digit Code applyCode allV allV_sound edge)
namespace Thomson18.Generation.Packed.Direct

def val (w j : Nat) := Nat.land 31 (Nat.shiftRight w (Nat.mul 5 j))
def cutMask (i n : Nat) :=
  Nat.xor (Nat.xor (ones 18 18) (Nat.shiftLeft 1 (Nat.mul 18 i))) (Nat.shiftLeft 1 (Nat.mul 18 n))

def fastCheck (q n i d rev s r f g target : Nat) :=
  let m := Nat.shiftRight f 90
  let t := Nat.shiftRight target 156
  let q' := Nat.shiftRight q 156
  let z := cutMask i n
  let rowI := Nat.shiftRight m (Nat.mul 18 i)
  let rowN := Nat.shiftRight m (Nat.mul 18 n)
  allBelow (fun j =>
    let a := val f j
    let b := val rev j
    Nat.blt a 18 && Nat.beq (val g a) j &&
    Nat.beq (slot 18 m j) (slot 18 t a) &&
    (Nat.beq i j || Nat.beq n j ||
      Nat.beq (Nat.land (Nat.shiftRight m a) z) (Nat.land (Nat.shiftRight q' j) z)) &&
    (Nat.beq (bit rowI a) 1 ==
      (Nat.beq n j || (Nat.blt b d && !(Nat.blt s b && Nat.blt b r)))) &&
    (Nat.beq (bit rowN a) 1 ==
      (Nat.beq i j || (Nat.ble s b && Nat.ble b r)))) 18

variable {q : Graph} {n : Nat} {i : Vertex} {R : Ring} {s r : Nat} {p : Code} {t : Graph}

def cert (q n : Nat) (i : Vertex) (R : Ring) (s r : Nat) (p : Code) (t : Graph) :=
  fastCheck q n i.val R.d R.order.rev s r p.fwd p.rev t

structure Line (q n : Nat) (i : Vertex) (R : Ring) (s r : Nat) (p : Code) (t : Graph) (j : Vertex) : Prop where
  ok : digit p.fwd j < 18
  back : val p.rev (digit p.fwd j) = j.val
  row : slot 18 (aligned p) j.val = slot 18 (matrix t) (digit p.fwd j)
  mask : i = j ∨ n = j.val ∨
    col (digit p.fwd j) i n (aligned p) = col j.val i n (matrix q)
  pivot : Nat.beq (bit ((aligned p) >>> (18 * i.val)) (digit p.fwd j)) 1 =
    (Nat.beq n j.val || (Nat.blt (digit R.order.rev j) R.d &&
      !(Nat.blt s (digit R.order.rev j) && Nat.blt (digit R.order.rev j) r)))
  fresh : Nat.beq (bit ((aligned p) >>> (18 * n)) (digit p.fwd j)) 1 =
    (Nat.beq i.val j.val ||
      (Nat.ble s (digit R.order.rev j) && Nat.ble (digit R.order.rev j) r))

theorem line (h : cert q n i R s r p t = true) (j : Vertex) : Line q n i R s r p t j := by
  unfold cert fastCheck at h
  dsimp only at h
  have e := (allBelow_iff _ _).mp h _ j.isLt
  simp only [Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,Bool.or_eq_true,beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := e
  exact ⟨ha,hb,hc,by simpa only [or_assoc,Fin.val_inj] using! hd,he,hf⟩

theorem code_ok (h : cert q n i R s r p t = true) : p.valid = true := by
  have ok (j) : digit p.fwd j < 18 := (line h j).ok
  have e (j) : (p.fn j).val = digit p.fwd j := Nat.mod_eq_of_lt (ok j)
  have u (j) : digit p.rev (p.fn j) = j.val := by
    change val p.rev (p.fn j).val = _
    rw [e]; exact (line h j).back
  have le (j) : applyCode p.rev (p.fn j) = j :=
    Fin.ext (by rw [applyCode,vertex,u];exact Nat.mod_eq_of_lt j.isLt)
  have surj := (Finite.injective_iff_surjective (f:=p.fn)).mp (Function.LeftInverse.injective le)
  have c (j) : digit p.rev j < 18 ∧ p.fn (applyCode p.rev j) = j := by
    obtain ⟨k,rfl⟩ := surj j
    rw [le,u]; exact ⟨k.isLt,rfl⟩
  unfold Code.valid allV
  exact (allBelow_iff _ _).mpr fun j _ => by
    simp only [Bool.and_eq_true,Nat.blt_eq,beq_iff_eq]
    exact ⟨⟨ok _,(c _).1⟩,le _,(c _).2⟩


theorem bit_iff (x k : ℕ) : Nat.beq (bit x k) 1 = x.testBit k := by
  apply Bool.eq_iff_iff.mpr
  change Nat.beq (1 &&& (x >>> k)) 1 = true ↔ _
  simp [Nat.beq_eq,Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]

theorem lookup_adj (ht : layout t = true)
    (h : cert q n i R s r p t = true) (x j : Vertex) :
    Nat.beq (bit ((aligned p) >>> (18*x.val)) (digit p.fwd j)) 1 =
      edge t (p.fn x) (p.fn j) := by
  have e (x) : (p.fn x).val = digit p.fwd x := Nat.mod_eq_of_lt (line h x).ok
  rw [bit_iff,Nat.testBit_shiftRight,← e j,← slot_bit _ _ _,(line h x).row,← e x,
    slot_bit,layout_bit ht]

theorem fast_pivot (hn : n < 18) (hi : i.val < n) (hc : cycles q n i R = true)
    (ht : layout t = true) (h : cert q n i R s r p t = true) (j : Vertex) :
    newEdge q n i R s r i j = edge t (p.fn i) (p.fn j) ∧
    newEdge q n i R s r (vertex n) j = edge t (p.fn (vertex n)) (p.fn j) := by
  have ev : (vertex n).val = n := Nat.mod_eq_of_lt hn
  rw [← lookup_adj ht h i j,← lookup_adj ht h (vertex n) j,ev,(line h j).pivot,(line h j).fresh]
  have a : Nat.beq n j.val = (j.val == n) := by
    apply Bool.eq_iff_iff.mpr;rw [Nat.beq_eq,beq_iff_eq];exact eq_comm
  have b : Nat.beq i.val j.val = (j == i) := by
    apply Bool.eq_iff_iff.mpr;rw [Nat.beq_eq,beq_iff_eq,Fin.val_inj];exact eq_comm
  rw [a,b,(ring_pos hc j).1]
  have t : edge q i j = Nat.blt (pos R j) R.d :=
    (ring_pos hc j).2.trans (congrArg (fun a => Nat.blt a R.d) (ring_pos hc j).1)
  constructor
  · by_cases e : j.val = n
    · simp [newEdge,hi.ne,e]
    by_cases z : j = i
    · subst j
      rw [← t]
      simp [newEdge,hi.ne]
    simp [newEdge,hi.ne,e,t,show (j == i) = false by simp [z]]
  · simp [newEdge,ev]

theorem fast_valid (hn : n < 18) (hi : i.val < n) (hc : cycles q n i R = true)
    (ht : layout t = true) (h : cert q n i R s r p t = true) :
    matrixMatch q t n i R s r p = true := by
  unfold matrixMatch allV
  refine (allBelow_iff _ _).mpr fun z _ => ?_
  let j := vertex z
  have c := line h j
  have a := fast_pivot hn hi hc ht h j
  have val : digit p.fwd j = (p.fn j).val := (Nat.mod_eq_of_lt c.ok).symm
  have row := c.row
  have mask := c.mask
  rw [val] at row mask
  simp only [Bool.and_eq_true,Nat.beq_eq,beq_iff_eq,Bool.or_eq_true]
  exact ⟨⟨⟨row,by simpa only [or_assoc,eq_comm,j] using mask⟩,a.1⟩,a.2⟩


#print axioms fast_valid
end Thomson18.Generation.Packed.Direct
