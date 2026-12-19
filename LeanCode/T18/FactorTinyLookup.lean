import T18.FactorTinyKernel
import T18.FactorCost
import T18.FactorGram

/-! The table is a checked partial function. Equality of all key bits is
verified before a value is read. A collision, out-of-range lookup or empty
slot cannot yield an accepted graph. -/
noncomputable section
namespace Thomson18.Tiny
open CAP CAP.Enum Prices
open FactorReplay (force)
set_option Elab.async false

def token (i u v : ℕ) := 703*i + (19*u+v)
def label (w : ℕ) := w >>> 56
def priceWord (w : ℕ) := w &&& 72057594037927935
def cost (z : ℕ) : ℤ := (z:ℤ) - 2^55

def SlotValid (w : ℕ) : Prop :=
  0 < w → Correction.Bound (columns 0) (index (label w / 703))
    (((label w % 703 / 19:ℕ):ℤ)-18)
    (((label w % 19:ℕ):ℤ)-9)
    (cost (priceWord w))

def checkSlot (w : ℕ) (p : Witness) : Bool :=
  if Nat.blt 0 w then
    Correction.valid (columns 0) (index (label w / 703))
      (((label w % 703 / 19:ℕ):ℤ)-18) (((label w % 19:ℕ):ℤ)-9)
      (cost (priceWord w)) p
  else true

theorem check_sound {w : ℕ} {p : Witness} (h : checkSlot w p = true) : SlotValid w :=
  fun hw => Correction.valid_bound (w := p)
    (by simpa only [checkSlot,Nat.blt_eq,if_pos hw] using h)

def Certified (B : Bank) : Prop := ∀ i, i < B.size → SlotValid (slot 76 B.data i)
def checkRange (B : Bank) (w : ℕ → Witness) (l n : ℕ) :=
  allBelow (fun j => checkSlot (slot 76 B.data (l+j)) (w (l+j))) n
def Part (B : Bank) (l n : ℕ) : Prop :=
  ∀ i, l ≤ i → i < l+n → SlotValid (slot 76 B.data i)

theorem from_range {B : Bank} {w : ℕ → Witness} {l n : ℕ}
    (h : checkRange B w l n = true) : Part B l n :=
  fun i hi hu =>
    have e : l + (i-l) = i := by omega
    e ▸ (check_sound ((allBelow_iff _ _).mp h (i-l) (by omega)))

theorem merge {B : Bank} {l n m : ℕ} (h : Part B l n) (k : Part B (l+n) m) :
    Part B l (n+m) :=
  fun i hi hu => if e : i < l+n then h i hi e else k i (by omega) (by omega)

theorem finish {B : Bank} (h : Part B 0 B.size) : Certified B :=
  fun i hi => h i (Nat.zero_le _) (by rwa [zero_add])

theorem token_spec (i u v : ℕ) (hu : u ≤ 36) (hv : v ≤ 18) :
    token i u v / 703 = i ∧ token i u v % 703 / 19 = u ∧ token i u v % 19 = v := by
  unfold token
  omega

def hit (w key : ℕ) := Nat.beq (label w) key && Nat.blt 0 w

def readAs (w key : ℕ) := if hit w key then priceWord w else bad

theorem read_eq (B : Bank) (key : ℕ) :
    read B key = readAs (slot 76 B.data (pos B key)) key :=
  force (slot 76 B.data (pos B key)) (fun w => readAs w key)

theorem readAs_correct {i u v w : ℕ} (hu : u ≤ 36) (hv : v ≤ 18) (h : SlotValid w)
    (hp : readAs w (token i u v) < bad) :
    Correction.Bound (columns 0) (index i) ((u:ℤ)-18) ((v:ℤ)-9)
      (cost (readAs w (token i u v))) :=
  have e : hit w (token i u v) = true :=
    Classical.byContradiction fun hn => hp.ne (if_neg hn)
  let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp e
  let hs := token_spec i u v hu hv
  by
    rw [readAs,if_pos e]
    simpa only [Nat.beq_eq.mp h1,hs.1,hs.2.1,hs.2.2] using h (Nat.blt_eq.mp h2)

theorem read_correct {B : Bank} (hb : 0 < B.size) (h : Certified B)
    {i u v : ℕ} (hu : u ≤ 36) (hv : v ≤ 18) (hp : read B (token i u v) < bad) :
    Correction.Bound (columns 0) (index i) ((u:ℤ)-18) ((v:ℤ)-9)
      (cost (read B (token i u v))) :=
  have he : pos B (token i u v) < B.size := Nat.mod_lt _ hb
  by rw [read_eq] at hp ⊢; exact readAs_correct hu hv (h _ he) hp

end Thomson18.Tiny

