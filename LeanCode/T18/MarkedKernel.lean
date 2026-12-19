import CAP.PSD.Kernel

/-! Endpoint data format and Lean4CAP acceptance test for §3.2. -/
namespace Thomson18.Marked
noncomputable section

def params (k : Nat) : CAP.PSD.Params :=
  ⟨14 - k + (if k = 0 then 0 else 1), 160, 51, 75, 96, 80, 4⟩

/-- Entries at scale 2^52. The CAP.PSD Gram decoder returns twice the raw
block, because it doubles diagonal slots. Off-diagonal slots are doubled
during packing. The slope is stored separately at scale 10^15. -/
structure Endpoint where
  common : Nat
  knot : Int
  slope : Nat
  bound : Nat
  tau : Int
  opening : Int
  normal : Int
  charge : Int
  force : List Int
  leg : List Nat
  blocks : List (Nat × Nat)

def raw (d : Endpoint) (k : Nat) := d.blocks.getD k (0,0)

def checked (d : Endpoint) (k : Nat) :=
  CAP.PSD.check (params k) (raw d k).1 (raw d k).2

def allChecked (d : Endpoint) : Nat → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k h => h && checked d k)

def metadata (d : Endpoint) : Bool :=
  let t := d.knot.natAbs
  let m := 10000 - t*t
  decide (d.common ≤ 1) && decide (t < 100) &&
  decide (d.slope^2*m ≤ 10^34) && decide (10^34 < (d.slope+1)^2*m) &&
  (d.force.length == 12) && (d.leg.length == 12) && (d.blocks.length == 13) &&
  (d.bound == 662760248659118)

def verify (d : Endpoint) : Bool := metadata d && allChecked d 13

theorem checked_of_all (d : Endpoint) {n : Nat} (h : allChecked d n = true) :
    ∀ k, k < n → checked d k = true :=
  Nat.rec (motive := fun n => allChecked d n = true → ∀ k, k < n → checked d k = true)
    (fun _ k hk => False.elim (Nat.not_lt_zero k hk))
    (fun n ih h k hk =>
      let hc : allChecked d n = true ∧ checked d n = true := Bool.and_eq_true_iff.mp h
      (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)).elim (ih hc.1 k)
        (fun e => e.symm ▸ hc.2)) n h
end
end Thomson18.Marked

