import T18.HistogramOrderTree

/-! Group a bounded portion of a bisection tree into one kernel decision.
Interior cut points require previously proved propositions. In particular
an empty arithmetic check cannot certify a missing subtree. -/
noncomputable section
namespace Thomson18.Histogram.Order
open CAP.Bernstein Crossing Crossing.Bern
open Mixed (thin)

inductive Fragment where
  | piece (c : Cut)
  | reuse
  | split (a : ℕ) (l r : Fragment)

def evaluations (j : ℕ) : Fragment → Box → ℕ → ℕ → Bool :=
  Fragment.rec (motive := fun _ => Box → ℕ → ℕ → Bool)
    (fun c => run j c)
    (fun _ _ _ => true)
    (fun a _ _ l r B X Y =>
      l (next B a 0) (child thin a 0 X) (child thin a 0 Y) &&
      r (next B a 1) (child thin a 1 X) (child thin a 1 Y))

def pending (j : ℕ) : Fragment → Box → ℕ → ℕ → Prop :=
  Fragment.rec (motive := fun _ => Box → ℕ → ℕ → Prop)
    (fun _ _ _ _ => True)
    (fun B X Y => SafeOn j B X Y)
    (fun a _ _ l r B X Y =>
      l (next B a 0) (child thin a 0 X) (child thin a 0 Y) ∧
      r (next B a 1) (child thin a 1 X) (child thin a 1 Y))

theorem join (j : ℕ) : ∀ t B X Y, evaluations j t B X Y = true →
    pending j t B X Y → SafeOn j B X Y :=
  Fragment.rec (motive := fun t => ∀ B X Y, evaluations j t B X Y = true →
      pending j t B X Y → SafeOn j B X Y)
    (fun c B X Y h _ => sound j c B X Y h)
    (fun _ _ _ _ h => h)
    (fun a _ _ l r _ _ _ h p => bisect a
      (l _ _ _ (Bool.and_eq_true_iff.mp h).1 p.1)
      (r _ _ _ (Bool.and_eq_true_iff.mp h).2 p.2))

#print axioms join
end Thomson18.Histogram.Order
