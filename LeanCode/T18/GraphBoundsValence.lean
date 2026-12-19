import T18.GraphBoundsPoleAssembly
import T18.GraphBoundsProofPole30
import T18.GraphBoundsProofPole31
import T18.GraphBoundsProofPole32
import T18.GraphBoundsProofPole33
import T18.GraphBoundsProofPole70
import T18.GraphBoundsProofPole71
import T18.GraphBoundsProofPole72
import T18.GraphBoundsProofPole73

noncomputable section
namespace Thomson18.Crossing.Star
open Finset CAP.Wsos CAP.ThreePoint
open scoped RealInnerProductSpace

open Queue DrawingCounts

theorem low_checks : Reps false :=
  ⟨Bern.Pole30.checked, Bern.Pole31.checked, Bern.Pole32.checked, Bern.Pole33.checked⟩

theorem high_checks : Reps true :=
  ⟨Bern.Pole70.checked, Bern.Pole71.checked, Bern.Pole72.checked, Bern.Pole73.checked⟩

theorem all_checks : ∀ d, FourTests d
  | false => low_checks.all
  | true => high_checks.all

theorem valence {X : Configuration} (hx : Competitive X)
    (hc : ∀ i j, i ≠ j → ⟪X i,X j⟫ ≤ 744/1000) : ValenceSums X :=
  of_tests all_checks hx (fun i j h => (hc i j h).trans (by norm_num))

#print axioms valence

end Thomson18.Crossing.Star

