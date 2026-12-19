import T18.GraphBoundsMarkedCommon
import T18.GraphBoundsMarkedUnary

namespace Thomson18.Marked.Special.Exterior

theorem Lateral.folded (h : Lateral) : Cell.Folded :=
  Outside.folded (h.outside unary)

#print axioms Lateral.folded
end Thomson18.Marked.Special.Exterior
