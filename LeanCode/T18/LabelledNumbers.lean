import T18.LabelledTotal
import T18.LabelledData

/-! Five concrete sets of chord bounds, directed losses, fixed costs and
triple credits. All target comparisons and domain tests are discharged.
The polynomial identities and local roundings remain explicit inputs. -/
noncomputable section
namespace Thomson18.Labelled
open Queue CAP.ThreePoint

namespace Ledger

structure LocalChecks (t : Ledger) (e : Label → Label → Uni) (S : Sheet) : Prop where
  pair : ∀ i j, i ≠ j → S.PairCheck e i j
  triple : ∀ i j k, Distinct3 i j k → S.TripleCheck i j k
  rounded : t.Rounding S

def Realized {t : Ledger} {w b : ℕ} (h : t.valid w b = true) (e : Label → Label → Uni) : Prop :=
  ∃ f : Forms, t.LocalChecks e (sheet (Bool.and_eq_true_iff.mp h).1 f)

theorem comparison {t : Ledger} {w b : ℕ} {e : Label → Label → Uni} (h : t.valid w b = true)
    (hr : Realized h e) : Comparison w e ((b : ℝ) / 10^18) :=
  let h' := Bool.and_eq_true_iff.mp h
  let ⟨f,hf⟩ := hr
  ⟨sheet h'.1 f, covers h'.1 f, hf.pair,hf.triple,total_sound h'.2 hf.rounded⟩

end Ledger

structure LocalIdentities : Prop where
  a : Ledger.Realized soloAVerified plainExtra
  b : Ledger.Realized soloBVerified plainExtra
  c : Ledger.Realized soloCVerified plainExtra
  flip : Ledger.Realized flipBoxVerified plainExtra
  last : Ledger.Realized deletionBoxVerified penaltyExtra

theorem five_of_local (h : LocalIdentities) : Five :=
  ⟨by simpa only [Nat.cast_ofNat] using Ledger.comparison soloAVerified h.a,
   by simpa only [Nat.cast_ofNat] using Ledger.comparison soloBVerified h.b,
   by simpa only [Nat.cast_ofNat] using Ledger.comparison soloCVerified h.c,
   by simpa only [Nat.cast_ofNat] using Ledger.comparison flipBoxVerified h.flip,
   by simpa only [Nat.cast_ofNat,B] using Ledger.comparison deletionBoxVerified h.last⟩

theorem final_bounds_of_local (h : LocalIdentities) : FinalBounds :=
  final_bounds (five_of_local h)

end Thomson18.Labelled
