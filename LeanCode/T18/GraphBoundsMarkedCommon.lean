import T18.GraphBoundsMarkedBand
import T18.GraphBoundsMarkedPair8
import T18.GraphBoundsMarkedPair9
import T18.GraphBoundsMarkedPair10
import T18.GraphBoundsMarkedPair11
import T18.GraphBoundsMarkedPair12
import T18.GraphBoundsMarkedPair13
import T18.GraphBoundsMarkedPair15
import T18.GraphBoundsMarkedPair16
import T18.GraphBoundsMarkedPair17

/-! Eliminate all ten common branches from the signed C03 tests. -/
noncomputable section
namespace Thomson18.Marked.Special
open Cell

theorem Outside.close (d : Outside) : CorrectNine :=
  ⟨d,lower8,upper8,
    lower9,upper9,
    lower10,upper10,
    lower11,upper11,
    lower12,upper12,
    lower13,upper13,
    lower15,upper15,
    lower16,upper16,
    lower17,upper17⟩

theorem Outside.folded (r : Outside) : Folded := r.close.folded

#print axioms Outside.close
#print axioms Outside.folded
end Thomson18.Marked.Special
