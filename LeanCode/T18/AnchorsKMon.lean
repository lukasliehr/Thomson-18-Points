import T18.AnchorsSparse
import T18.AnchorsK

/-! # Sparse integer tables as kernel polynomials -/
namespace Thomson18.Anchors.Refl

noncomputable def ofMons (l : List Mon) : Pol :=
  l.map fun m => ⟨m.i, m.j, m.k, (m.pos : Rat) - (m.neg : Rat)⟩

/-- Order-independent conversion of a table. -/
noncomputable def sortMons (l : List Mon) : Pol := sortPol (ofMons l)

end Thomson18.Anchors.Refl
