import T18.OrderedSpanInputs
import T18.OrderedSpanCells
import T18.VectorBlocks
import T18.FactorTinyProof

/-! The independent calibration set uses real census positions, direct witnesses,
three relabelled templates and the certified extension of the prop3 trit table. -/
noncomputable section
namespace Thomson18.Tiny.SpanSample
open CAP CAP.Enum Queue Whole Whole.Factor Whole.Factor.Permute
set_option Elab.async false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000

theorem check_sound (hc : ∀ X, Competitive X → Cover.Constraints X) (record : Input)
    (ok : valid record = true) : DomainConditions → Rejects (readKey record) := by
  cases record with
  | trit b r =>
    intro _ X hx hg
    have score : Tiny.run table (key b (Ordinary.ordinal r)) (Ordinary.fst r) (Ordinary.snd r) = true := by
      rw [← Ordinary.Roll.plain_eq]
      exact (Bool.and_eq_true_iff.mp ok).2
    exact Tiny.sound (B := table) (g := key b (Ordinary.ordinal r))
      (n := Ordinary.fst r) (m := Ordinary.snd r) positive certified
      score hx (hc X hx) hg
  | direct b r =>
    exact Vector.simple (Direct.run_sound (b := b) (x := r) (Bool.and_eq_true_iff.mp ok).2)
  | p00 b r =>
    exact Vector.reject (b := b) (x := r) Vector.certP00 ok
  | p01 b r =>
    exact Vector.reject (b := b) (x := r) Vector.certP01 ok
  | p02 b r =>
    exact Vector.reject (b := b) (x := r) Vector.certP02 ok

theorem done (hc : ∀ X, Competitive X → Cover.Constraints X) : Vector.Done keys := by
  intro g hg
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
  exact check_sound hc r ((allList_iff valid samples).mp all_pass r hr)

theorem discharge_with {bs : List Block} {xs : List ℕ} (hbs : Vector.Ready bs)
    (hxs : Vector.Done xs) (h : Vector.Remaining bs (keys ++ xs))
    (hc : ∀ X, Competitive X → Cover.Constraints X) : FactorChecks census 5 :=
  Vector.discharge hbs (Vector.together (done hc) hxs) h hc

#print axioms done
#print axioms discharge_with
end Thomson18.Tiny.SpanSample

