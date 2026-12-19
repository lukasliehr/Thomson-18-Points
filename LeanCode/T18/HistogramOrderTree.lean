import T18.HistogramOrder

/-! Proof by reflection for ordered dyadic boxes. The skip rule acts before
inspecting either coefficient array, and uses a strict integer comparison. -/
noncomputable section
namespace Thomson18.Histogram.Order
open CAP.Bernstein Crossing Crossing.Bern
open Mixed (thin)

def rejects (j : ℕ) (B : Box) : Bool :=
  (decide (j ≠ 2) && beyond (B 0) (B 1)) || (decide (j ≠ 1) && beyond (B 1) (B 2))

def SafeOn (j : ℕ) (B : Box) (X Y : ℕ) : Prop :=
  ∀ x, sorted j x → ∀ u v, represents B u v x →
    (∀ a, 0 ≤ u a) → (∀ a, 0 ≤ v a) → Bad thin X u v true → Bad thin Y u v false → False

theorem reject_box {j : ℕ} {B : Box} {X Y : ℕ} (h : rejects j B = true) : SafeOn j B X Y :=
  fun x hs u v he hu hv _ _ =>
    let conflict (a b : ℕ) (hle : x a ≤ x b) (hn : beyond (B a) (B b) = true) :=
      incompatible (he a).1 (he b).1 (hu _) (hv _) (hu _) (hv _)
        ((he a).2.trans_le (hle.trans_eq (he b).2.symm)) hn
    (Bool.or_eq_true_iff.mp h).elim
      (fun h₁ => let p := Bool.and_eq_true_iff.mp h₁; conflict 0 1 (hs.1 (of_decide_eq_true p.1)) p.2)
      (fun h₂ => let p := Bool.and_eq_true_iff.mp h₂; conflict 1 2 (hs.2 (of_decide_eq_true p.1)) p.2)

theorem keep {j : ℕ} {B : Box} {X Y : ℕ} (h : Safe thin X Y) : SafeOn j B X Y :=
  fun _ _ u v _ => h u v

theorem bisect {j : ℕ} {B : Box} {X Y : ℕ} (a : ℕ)
    (h0 : SafeOn j (next B a 0) (child thin a 0 X) (child thin a 0 Y))
    (h1 : SafeOn j (next B a 1) (child thin a 1 X) (child thin a 1 Y)) :
    SafeOn j B X Y :=
  fun x hs u v he hu hv hx hy =>
    let aX := descend thin Mixed.pre a X hu hv hx
    let aY := descend thin Mixed.pre a Y hu hv hy
    if h : u (min a 2) ≤ v (min a 2) then
      let lo := (if_pos h).mp aX
      h0 x hs _ _ (right he a) hu lo.1 lo.2 ((if_pos h).mp aY).2
    else
      let hi := (if_neg h).mp aX
      h1 x hs _ _ (left he a) hi.1 hi.2.1 hi.2.2 ((if_neg h).mp aY).2.2

inductive Cut where
  | drop
  | check (t : Mixed.Piece)
  | split (axis : ℕ) (l r : Cut)

def run (j : ℕ) : Cut → Box → ℕ → ℕ → Bool :=
  Cut.rec (motive := fun _ => Box → ℕ → ℕ → Bool)
    (fun B _ _ => rejects j B)
    (fun t _ X Y => Mixed.pass t X Y)
    (fun a _ _ l r B X Y =>
      l (next B a 0) (child thin a 0 X) (child thin a 0 Y) &&
      r (next B a 1) (child thin a 1 X) (child thin a 1 Y))

theorem sound (j : ℕ) : ∀ t B X Y, run j t B X Y = true → SafeOn j B X Y :=
  Cut.rec (motive := fun t => ∀ B X Y, run j t B X Y = true → SafeOn j B X Y)
    (fun _ _ _ h => reject_box h)
    (fun t _ X Y h => keep (Mixed.sound t X Y h))
    (fun a _ _ l r _ _ _ h => bisect a
      (l _ _ _ (Bool.and_eq_true_iff.mp h).1) (r _ _ _ (Bool.and_eq_true_iff.mp h).2))

theorem position {k q X Y A : ℕ} {D : Shared.Array}
    (hg : D.Verified) (hb : D.thin = thin) (he : Y = D.narrow)
    (hs : (Mixed.pack q X A).Verified) (h : SafeOn k unit A Y)
    (x y z : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (hdet : pEval D.wide D.power x y z ≤ 0)
    (ho : sorted k (Shared.Array.args x y z)) : 0 ≤ pEval Mixed.wide X x y z :=
  let v := Shared.Array.args x y z
  let u := fun a => 1-v a
  let hv : ∀ a, 0 ≤ v a := fun a => by
    unfold v Shared.Array.args
    split_ifs <;> first | exact hx.1 | exact hy.1 | exact hz.1
  let hu : ∀ a, 0 ≤ u a := fun a => sub_nonneg.mpr
    (by unfold v Shared.Array.args; split_ifs <;> first | exact hx.2 | exact hy.2 | exact hz.2)
  let hD : Bad thin D.narrow u v false :=
    hb ▸ Shared.Array.witness hg x y z hx hy hz false hdet (fun e => by contradiction)
  le_of_not_gt fun h₀ =>
    h v ho _ _ (root v) hu hv (Shared.Array.witness hs x y z hx hy hz true h₀.le
      (fun _ => h₀)) (he.symm ▸ hD)

#print axioms sound
end Thomson18.Histogram.Order

