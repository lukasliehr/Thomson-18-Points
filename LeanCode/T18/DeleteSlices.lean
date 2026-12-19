import T18.DeletePacket

/-!
Join Boolean range checks over consecutive index intervals. A long reply
dictionary can then be validated in several bounded kernel evaluations.
-/
noncomputable section
open CAP CAP.Enum
namespace Thomson18.Deletion.Images.Slices

theorem join {f : ℕ → Bool} (m n k : ℕ) (hk : m + n = k)
    (h₁ : allBelow f m = true) (h₂ : allBelow (fun i => f (m+i)) n = true) :
    allBelow f k = true :=
  (allBelow_iff f k).mpr fun i hi =>
    if h : i < m then (allBelow_iff f m).mp h₁ i h
    else
      have e : m + (i - m) = i := by omega
      have lt : i - m < n := by omega
      have here := (allBelow_iff (fun i => f (m+i)) n).mp h₂ (i - m) lt
      (congrArg f e).symm.trans here

#print axioms join
end Thomson18.Deletion.Images.Slices
