import T18.DrawingEmbedUnpack
import T18.DrawingEmbedDirect

/-!
Check each cyclic link in one pass through the 18 labels. The reverse
digit under the forward label suffices by injectivity on a finite set.
This adapts the link test from the 17-site MapPackedRow module.
-/
noncomputable section
open CAP CAP.Enum
open Thomson18.Queue (Vertex vertex digit Code applyCode allV allV_sound edge)
namespace Thomson18.Generation.Packed.Fuse
open Direct (val bit_iff)
open Wire

def checkLink (q : Graph) (n : ℕ) (i : Vertex) (R : Ring) : Bool :=
  let m := matrix q
  let row := Nat.shiftRight m (Nat.mul 18 i.val)
  let f := R.order.fwd
  let d := R.d
  Nat.ble 4 d && Nat.blt d n && Nat.beq (pref R 0) 0 &&
  allBelow (fun j =>
    let z := val f j
    Nat.blt z 18 &&
    Nat.beq (val R.order.rev z) j &&
    (Nat.beq (bit row z) 1 == Nat.blt j d) &&
    (!Nat.blt j d ||
     (Nat.beq (bit m (Nat.add (Nat.mul 18 z) (val f (Nat.mod (Nat.succ j) d)))) 1 &&
       Nat.beq (pref R (Nat.succ j)) (Nat.lor (pref R j) (Nat.shiftLeft 1 z))))) 18

variable {q : Graph} {n : Nat} {i : Vertex} {R : Ring}

theorem links_ok (hn : n < 18) (hq : layout q = true) (h : checkLink q n i R = true) :
    cycles q n i R = true ∧ prefixOK R = true := by
  unfold checkLink at h
  dsimp only at h
  obtain ⟨u,c⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨v,pre⟩ := Bool.and_eq_true_iff.mp u
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp v
  have hd := (Nat.blt_eq.mp hi).trans hn
  have tests (j : Vertex) := (allBelow_iff _ _).mp c j.val j.isLt
  have ok (j : Vertex) : digit R.order.fwd j < 18 :=
    Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (tests j)).1).1).1
  have e (j : Vertex) : (R.order.fn j).val = digit R.order.fwd j := Nat.mod_eq_of_lt (ok j)
  have back (j : Vertex) : digit R.order.rev (R.order.fn j) = j.val := by
    change val R.order.rev (R.order.fn j).val = _
    rw [e]
    exact Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (tests j)).1).1).2
  have inv (j : Vertex) : applyCode R.order.rev (R.order.fn j) = j :=
    Fin.ext (by rw [applyCode,vertex,back]; exact Nat.mod_eq_of_lt j.isLt)
  have surj := (Finite.injective_iff_surjective (f:=R.order.fn)).mp (Function.LeftInverse.injective inv)
  have valid : R.order.valid = true := by
    unfold Code.valid allV
    refine (allBelow_iff _ _).mpr (fun j _ => ?_)
    obtain ⟨k,hk⟩ := surj (vertex j)
    rw [← hk]
    simp only [Bool.and_eq_true,Nat.blt_eq,beq_iff_eq,inv,back]
    exact ⟨⟨ok _,k.isLt⟩,trivial,trivial⟩
  have succ (j : ℕ) (hj : j < R.d) :
      edge q (R.order.fn (vertex j)) (R.order.fn (vertex ((j+1)%R.d))) = true ∧
      Nat.beq (pref R (Nat.succ j)) (Nat.lor (pref R j)
        (Nat.shiftLeft 1 (digit R.order.fwd (vertex j)))) = true := by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp ((allBelow_iff _ _).mp c j (hj.trans hd))).2).resolve_left
        (by rw [Nat.blt_eq.mpr hj];decide))
    have eq (k : ℕ) (hk : k < 18) : (R.order.fn (vertex k)).val = val R.order.fwd k :=
      by rw [e]; change val _ (vertex k).val = _; rw [show (vertex k).val = k from Nat.mod_eq_of_lt hk]
    constructor
    · rw [← layout_bit hq,eq _ (hj.trans hd),eq _ ((Nat.mod_lt _ (by omega)).trans hd),← bit_iff]
      exact a
    · rw [show digit R.order.fwd (vertex j) = val R.order.fwd j from (e _).symm.trans (eq _ (hj.trans hd))]
      exact b
  have row (j : Vertex) : edge q i (R.order.fn j) = Nat.blt j.val R.d := by
    rw [← layout_bit hq,e,← Nat.testBit_shiftRight,← bit_iff]
    exact eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (tests j)).1).2
  refine ⟨?_,Bool.and_eq_true_iff.mpr ⟨pre,(allBelow_iff _ _).mpr fun j hj => (succ _ hj).2⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨valid,lo⟩,hi⟩,
     (allBelow_iff _ _).mpr (fun _ _ => beq_iff_eq.mpr (row _))⟩,
    (allBelow_iff _ _).mpr fun j hj => (succ _ hj).1⟩

def options (b : Bank) (q n : ℕ) (i : Vertex) (d : LinkData) :=
  checkLink q n i d.ring &&
  allBelow (fun r => allBelow (fun s => !legal d.ring s r ||
    frcN (slot 173 d.codes (address s r)) (attempt b q n i d s r) ||
    !bounded q n i d.ring s r) (Nat.sub r 1)) d.size

def test (b : Bank) (n : ℕ) (w : Item) :=
  Unpack.valid w.key && allBelow (fun j =>
    match w.links[j]? with
    | none => false
    | some d => options b w.key n (vertex j) d) n

theorem batch {b : Bank} {n : ℕ} {src : List Item}
    (hn : n < 18) (h : allList (test b n) src = true) : Checked b n src := by
  intro w hw
  obtain ⟨v,s⟩ := Bool.and_eq_true_iff.mp ((allList_iff _ _).mp h w hw)
  have hq := Unpack.sound v
  refine Bool.and_eq_true_iff.mpr ⟨hq,(allBelow_iff _ _).mpr fun j hj => ?_⟩
  have u := (allBelow_iff _ _).mp s j hj
  cases he : w.links[j]? with
  | none => rw [he] at u; contradiction
  | some d =>
    rw [he] at u
    have y : options b w.key n (vertex j) d = true := u
    obtain ⟨k,r⟩ := Bool.and_eq_true_iff.mp y
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr (links_ok hn hq k),r⟩

#print axioms batch
end Thomson18.Generation.Packed.Fuse
