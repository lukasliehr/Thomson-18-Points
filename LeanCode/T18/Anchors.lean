import T18.AnchorsConversion
import T18.AnchorsGuarded

/-! # The two marked anchors, Section 3.1

All four descending cap bands and all fourteen common-free bands are
closed at both ends. In particular the final cap is strict.
-/
namespace Thomson18.Anchors
open scoped RealInnerProductSpace

theorem strict_cap {X : Configuration} (hy : Admissible X) (hs : Gap.Stationary X)
    (he : energy X ≤ 120.08446745) {i j : Label} (hij : i ≠ j) :
    ⟪X i,X j⟫ < 744/1000 :=
  have c : CapAt X (760/1000) :=
    fun r s h => (cap conversion hy hs he r s h).trans (by norm_num)
  let hu := c i j hij
  lt_of_not_ge fun hl =>
    no_blend cap3.cert cap4.cert hy hs he hij (by norm_num) (by norm_num) hl hu
      (fun k hk =>
        let ⟨hi,hj⟩ := mem_rest hk
        have hp := final_sign hy i j k (c i k hi) (c j k hj) hl hu
        blend_positive _ _ hy hij hk (by norm_num) hl hu (by norm_num)
          (by norm_num [num3]) (hp.trans_le (conversion.fourth _ _ _ (norm_nonneg _)
            (norm_nonneg _) (by linarith only [hl]))))

theorem C02 {X : Configuration} (hy : Admissible X) (hs : Gap.Stationary X)
    (he : energy X ≤ 120.08446745) : Marked.Cap X ∧ Marked.Central X :=
  let hc := cap conversion hy hs he
  ⟨hc,central_closed hy hs he hc⟩

#print axioms strict_cap
#print axioms C02
end Thomson18.Anchors

