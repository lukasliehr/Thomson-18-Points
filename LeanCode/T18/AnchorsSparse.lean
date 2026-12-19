import CAP.Subdivision.BernSound

/-! # Sparse integer input to Lean4CAP's trivariate Bernstein checker -/
noncomputable section
namespace Thomson18.Anchors
open CAP CAP.Bernstein Finset

structure Mon where
  i : ℕ
  j : ℕ
  k : ℕ
  pos : ℕ
  neg : ℕ

def index (n i j k : ℕ) : ℕ :=
  Nat.add i (Nat.mul (Nat.succ n) (Nat.add j (Nat.mul (Nat.succ n) k)))

def Mon.key (a : Mon) (n : ℕ) := index n a.i a.j a.k

def good (n : ℕ) : List Mon → Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih =>
    Nat.ble a.i n && Nat.ble a.j n && Nat.ble a.k n && ih)

def total (f : Mon → ℕ) : List Mon → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add (f a) ih)

def digits (p : Params) (f : Mon → ℕ) : List Mon → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih =>
    Nat.add (Nat.shiftLeft (f a) (Nat.mul p.V (a.key p.n))) ih)

def tally (n : ℕ) (f : Mon → ℕ) (e : ℕ) : List Mon → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih =>
    (if e = a.key n then f a else 0) + ih)

def offset (p : Params) : ℕ := Nat.shiftLeft 1 (Nat.sub p.aH 1)
def pack (p : Params) (l : List Mon) : ℕ :=
  Nat.sub (Nat.add (Nat.mul (offset p) (ones p.V (cube p.n))) (digits p Mon.pos l))
    (digits p Mon.neg l)

def valid (p : Params) (l : List Mon) : Bool :=
  Nat.ble 1 p.V && Nat.ble (total Mon.neg l) (offset p) &&
    Nat.blt (Nat.add (offset p) (total Mon.pos l)) (Nat.shiftLeft 1 p.V) && good p.n l

theorem good_cons {n : ℕ} {a : Mon} {l : List Mon} (h : good n (a::l) = true) :
    a.i ≤ n ∧ a.j ≤ n ∧ a.k ≤ n ∧ good n l = true := by
  simpa only [good, Bool.and_eq_true, Nat.ble_eq, and_assoc] using h

theorem index_lt {n a b c : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) :
    index n a b c < cube n :=
  have h1 : b+(n+1)*c < (n+1)*(n+1) :=
    calc
      _ < (n+1)+(n+1)*c := Nat.add_lt_add_right (Nat.lt_succ_of_le hb) _
      _ = (n+1)*(c+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_succ hc)
  show a+(n+1)*(b+(n+1)*c) < (n+1)*(n+1)*(n+1) from
    calc
      _ < (n+1)+(n+1)*(b+(n+1)*c) := Nat.add_lt_add_right (Nat.lt_succ_of_le ha) _
      _ = (n+1)*(b+(n+1)*c+1) := by ring
      _ ≤ (n+1)*((n+1)*(n+1)) := Nat.mul_le_mul_left _ h1
      _ = _ := (mul_assoc _ _ _).symm

theorem tally_bound (n : ℕ) (f : Mon → ℕ) (e : ℕ) : ∀ l, tally n f e l ≤ total f l
  | [] => le_rfl
  | a::l => Nat.add_le_add (by split <;> simp) (tally_bound n f e l)

theorem pack_digits (p : Params) (f : Mon → ℕ) : ∀ l, good p.n l = true →
    packSum p.V (cube p.n) (fun e => tally p.n f e l) = digits p f l
  | [], _ => by simp [packSum,tally,digits]
  | a::l, h =>
    let ⟨hi,hj,hk,hl⟩ := good_cons h
    have key : a.key p.n < cube p.n := index_lt hi hj hk
    show packSum p.V (cube p.n)
      (fun e => (if e = a.key p.n then f a else 0) + tally p.n f e l) =
      (f a <<< (p.V * a.key p.n)) + digits p f l from by
      rw [packSum_add, packSum_single _ _ _ _ key, pack_digits p f l hl, Nat.shiftLeft_eq]

theorem pack_coef {p : Params} {l : List Mon} (h : valid p l = true)
    (e : ℕ) (he : e < cube p.n) :
    coef p (pack p l) e = (tally p.n Mon.pos e l : ℤ) - tally p.n Mon.neg e l :=
  let ⟨hu,hg⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hv,hp⟩ := Bool.and_eq_true_iff.mp hu
  let ⟨hw,hn⟩ := Bool.and_eq_true_iff.mp hv
  have hw' : 0 < p.V := Nat.le_of_ble_eq_true hw
  have hn' : total Mon.neg l ≤ offset p := Nat.le_of_ble_eq_true hn
  have hp' : offset p + total Mon.pos l < 2^p.V :=
    (Nat.blt_eq.mp hp).trans_eq (Nat.one_shiftLeft _)
  let u := fun i => offset p + tally p.n Mon.pos i l
  let v := fun i => tally p.n Mon.neg i l
  have le : ∀ i, i < cube p.n → v i ≤ u i :=
    fun i _ => ((tally_bound _ _ _ _).trans hn').trans (Nat.le_add_right _ _)
  have lt : ∀ i, i < cube p.n → u i - v i < 2^p.V :=
    fun i _ => (Nat.sub_le _ _).trans_lt
      ((Nat.add_le_add_left (tally_bound _ _ _ _) _).trans_lt hp')
  have hpck : pack p l = packSum p.V (cube p.n) (fun i => u i - v i) :=
    calc
      _ = packSum p.V (cube p.n) u - packSum p.V (cube p.n) v := by
        simp only [u, v, packSum_add, packSum_const, pack_digits p _ _ hg,
          ← ones_eq _ _ hw']
        rfl
      _ = _ := packSum_sub _ _ _ _ le
  have ho : offset p = 2 ^ (p.aH - 1) := Nat.one_shiftLeft _
  by
    rw [coef, hpck, slot_packSum _ _ _ lt e he, Int.ofNat_sub (le e he)]
    simp [u,v,ho]
    ring

end Thomson18.Anchors

