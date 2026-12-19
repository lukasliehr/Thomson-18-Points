import T18.OrderedBase
import T18.OrderedChecks

/-! Simultaneous cuts at an extreme coordinate of each orbit.
A stage uses the same input box in every exceptional set.
The nonidentity symmetry, when present, is an involution. -/
noncomputable section
namespace Thomson18.Ordered
open CAP.Enum

def signed (c : Cut) (u : ℝ) : ℝ := if high c then u else -u

def Exceptional (a : Stage) (c : Cut) (Y : Configuration) : Prop :=
  InBox a.start Y ∧
  signed c (threshold c) ≤ signed c (value Y c.p) ∧
  signed c (value Y (a.partner c)) ≤ signed c (value Y c.p)

def Excluded (a : Stage) (c : Cut) : Prop :=
  ∀ Y, Admissible Y → Exceptional a c Y → U < energy Y

def StageDone (a : Stage) := ∀ c ∈ a.rows, Excluded a c

theorem move_ok {a : Stage} (h : valid a = true) : a.move.valid = true :=
  (Bool.and_eq_true_iff.mp h).1

theorem box_stable {a : Stage} (h : valid a = true) : stable a.start a.move = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1

theorem twist_twice {a : Stage} (h : valid a = true) (p : Pair) :
    a.move.send (a.move.send p) = p :=
  eq_of_beq (every_sound
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2).1 p)

theorem follows_ok {a : Stage} (h : valid a = true) (p : Pair) : follows a p = true :=
  every_sound (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2).2 p

theorem moved {a : Stage} (h : valid a = true) (Y : Configuration) (c : Cut) :
    let Y' := Y ∘ perm a.move (move_ok h)
    value Y' c.p = value Y (a.partner c) ∧ value Y' (a.partner c) = value Y c.p :=
  ⟨value_perm (move_ok h) Y c.p,
   (value_perm (move_ok h) Y (a.partner c)).trans (congrArg (value Y) (twist_twice h c.p))⟩

theorem extreme {a : Stage} {c : Cut} (h : valid a = true) (hex : Excluded a c)
    {Y : Configuration} (hy : Admissible Y) (he : energy Y ≤ U) (hb : InBox a.start Y) :
    signed c (value Y c.p) ≤ signed c (threshold c) ∧
    signed c (value Y (a.partner c)) ≤ signed c (threshold c) :=
  let σ := perm a.move (move_ok h)
  have hs := moved h Y c
  have hm : InBox a.start (Y ∘ σ) := inBox_perm (move_ok h) (box_stable h) hb
  have h₁ : signed c (value Y (a.partner c)) ≤ signed c (value Y c.p) →
      signed c (value Y c.p) ≤ signed c (threshold c) :=
    fun ho => le_of_not_gt fun hv => he.not_gt (hex Y hy ⟨hb,hv.le,ho⟩)
  have h₂ : signed c (value Y c.p) ≤ signed c (value Y (a.partner c)) →
      signed c (value Y (a.partner c)) ≤ signed c (threshold c) :=
    fun ho => le_of_not_gt fun hv =>
      have hp : signed c (threshold c) ≤ signed c (value (Y ∘ σ) c.p) :=
        hv.le.trans_eq (congrArg (signed c) hs.1.symm)
      have hq : signed c (value (Y ∘ σ) (a.partner c)) ≤ signed c (value (Y ∘ σ) c.p) :=
        (congrArg (signed c) hs.2).trans_le (ho.trans_eq (congrArg (signed c) hs.1.symm))
      ((perm_energy Y σ).trans_le he).not_gt (hex _ (perm_adm hy σ) ⟨hm,hp,hq⟩)
  (le_total _ _).elim
    (fun ho => ⟨h₁ ho, ho.trans (h₁ ho)⟩)
    (fun ho => ⟨ho.trans (h₂ ho),h₂ ho⟩)

theorem covered {a : Stage} (h : valid a = true) (ha : StageDone a)
    {Y : Configuration} (hy : Admissible Y) (he : energy Y ≤ U) (hb : InBox a.start Y)
    (i : Pair) (d : Bool) (k : Nat) (hw : a.rows.any (covers a i d k) = true) :
    if d then value Y i ≤ (k : ℝ) else (k : ℝ) ≤ value Y i :=
  let ⟨c,hc,hw'⟩ := List.any_eq_true.mp hw
  have hh : (i = c.p ∨ i = a.partner c) ∧ high c = d ∧ threshold c = k :=
    by simpa only [covers, Bool.and_eq_true_iff, Bool.or_eq_true_iff, beq_iff_eq] using hw'
  let ex := extreme h (ha c hc) hy he hb
  have key : signed c (value Y i) ≤ signed c (threshold c) :=
    hh.1.elim (fun eq => eq.symm ▸ ex.1) (fun eq => eq.symm ▸ ex.2)
  by cases d <;> simpa [signed,hh.2.1,hh.2.2] using key

theorem propagate {a : Stage} (h : valid a = true) (ha : StageDone a)
    {Y : Configuration} (hy : Admissible Y) (he : energy Y ≤ U) (hb : InBox a.start Y) :
    InBox a.stop Y :=
  fun i =>
    let hp := Bool.and_eq_true_iff.mp (follows_ok h i)
    ⟨(Bool.or_eq_true_iff.mp hp.1).elim
      (fun e => (congrArg (Nat.cast (R := ℝ)) (Nat.beq_eq.mp e)).symm.trans_le (hb i).1)
      (covered h ha hy he hb i false _),
     (Bool.or_eq_true_iff.mp hp.2).elim
      (fun e => (hb i).2.trans_eq (congrArg (Nat.cast (R := ℝ)) (Nat.beq_eq.mp e)))
      (covered h ha hy he hb i true _)⟩

theorem stages_sound {Y : Configuration} (hy : Admissible Y) (he : energy Y ≤ U) :
    ∀ (l : List Stage) {b t : Nat}, allList valid l = true → link l b t = true →
      (∀ a ∈ l, StageDone a) → InBox b Y → InBox t Y
  | [], _, _, _, e, _, hb => (Nat.beq_eq.mp e) ▸ hb
  | a::l, b, t, h, e, hdone, hb =>
    let hv := Bool.and_eq_true_iff.mp (show (valid a && allList valid l) = true from h)
    let hl := Bool.and_eq_true_iff.mp (show (Nat.beq b a.start && link l a.stop t) = true from e)
    have hi : InBox a.start Y := (Nat.beq_eq.mp hl.1) ▸ hb
    have hn := propagate hv.1 (hdone a List.mem_cons_self) hy he hi
    stages_sound hy he l hv.2 hl.2 (fun _ ha => hdone _ (List.mem_cons_of_mem _ ha)) hn

theorem included {b t : Nat} {Y : Configuration} (h : inside b t = true)
    (hb : InBox b Y) : InBox t Y :=
  fun i =>
    let hh := Bool.and_eq_true_iff.mp (every_sound h i)
    ⟨(Nat.cast_le.mpr (Nat.ble_eq.mp hh.1)).trans (hb i).1,
     (hb i).2.trans (Nat.cast_le.mpr (Nat.ble_eq.mp hh.2))⟩

end Thomson18.Ordered

