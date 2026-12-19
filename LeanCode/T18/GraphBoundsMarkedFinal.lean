import T18.GraphBoundsMarkedTreeOnly
import T18.GraphBoundsMarkedSign0
import T18.GraphBoundsMarkedSign1
import T18.GraphBoundsMarkedSign2
import T18.GraphBoundsMarkedSign3
import T18.GraphBoundsMarkedSign5
import T18.GraphBoundsMarkedSign6
import T18.GraphBoundsMarkedSign8L
import T18.GraphBoundsMarkedSign8H
import T18.GraphBoundsMarkedSign9L
import T18.GraphBoundsMarkedSign9H
import T18.GraphBoundsMarkedSign10L
import T18.GraphBoundsMarkedSign10H
import T18.GraphBoundsMarkedSign11L
import T18.GraphBoundsMarkedSign11H
import T18.GraphBoundsMarkedSign12L
import T18.GraphBoundsMarkedSign12H
import T18.GraphBoundsMarkedSign13L
import T18.GraphBoundsMarkedSign13H
import T18.GraphBoundsMarkedSign14L
import T18.GraphBoundsMarkedSign14H
import T18.GraphBoundsMarkedSign15L
import T18.GraphBoundsMarkedSign15H
import T18.GraphBoundsMarkedSign16L
import T18.GraphBoundsMarkedSign16H
import T18.GraphBoundsMarkedSign17L
import T18.GraphBoundsMarkedSign17H

/-! All 52 lateral comparison trees are checked, and with the ten common
bands the marked sign tests need no further numerical input. -/
noncomputable section
namespace Thomson18.Marked.Special.Exterior

theorem allLateral : Lateral :=
  ⟨okN0LZ, okN0HZ, okN1LZ, okN1HZ,
   okN2LZ, okN2HZ, okN3LZ, okN3HZ,
   okN5LZ, okN5HZ, okN6LZ, okN6HZ,
   okN8LP, okN8LM, okN8HP, okN8HM,
   okN9LP, okN9LM, okN9HP, okN9HM,
   okN10LP, okN10LM, okN10HP, okN10HM,
   okN11LP, okN11LM, okN11HP, okN11HM,
   okN12LP, okN12LM, okN12HP, okN12HM,
   okN13LP, okN13LM, okN13HP, okN13HM,
   okN14LP, okN14LM, okN14HP, okN14HM,
   okN15LP, okN15LM, okN15HP, okN15HM,
   okN16LP, okN16LM, okN16HP, okN16HM,
   okN17LP, okN17LM, okN17HP, okN17HM⟩

theorem allFolded : Cell.Folded := Lateral.folded allLateral

#print axioms allLateral
#print axioms allFolded
end Thomson18.Marked.Special.Exterior
