import T18.GraphBoundsMarkedScope

/-! Corrected subdivision conventions. The first child runs from the
midpoint to the upper endpoint. The second child runs from the midpoint
to the lower endpoint, so it reverses that coordinate at later splits.
All twenty proposed cuts passed the independent homogeneous integer
replay in tools/boundsReplay.py. The remaining fields are Lean checks. -/
noncomputable section
namespace Thomson18.Marked.Special
open Cell
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

def upperCut14 : CAP.Bernstein.Tree := (.split 1 (.split 2 .leaf .leaf) .leaf)
def lowerCut14 : CAP.Bernstein.Tree := (.split 1 (.split 2 (.split 1 .leaf .leaf) .leaf) .leaf)
def upperCut8 : CAP.Bernstein.Tree := (.split 1 (.split 2 .leaf (.split 1 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) .leaf))
def lowerCut8 : CAP.Bernstein.Tree := (.split 1 (.split 2 .leaf (.split 1 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) .leaf))
def upperCut9 : CAP.Bernstein.Tree := (.split 1 (.split 2 .leaf (.split 1 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) .leaf))
def lowerCut9 : CAP.Bernstein.Tree := (.split 1 (.split 2 .leaf (.split 1 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) .leaf))
def upperCut10 : CAP.Bernstein.Tree := (.split 1 (.split 2 .leaf (.split 1 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) .leaf))
def lowerCut10 : CAP.Bernstein.Tree := (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))
def upperCut11 : CAP.Bernstein.Tree := (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))
def lowerCut11 : CAP.Bernstein.Tree := (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))
def upperCut12 : CAP.Bernstein.Tree := (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))
def lowerCut12 : CAP.Bernstein.Tree := (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))
def upperCut13 : CAP.Bernstein.Tree := (.split 1 (.split 2 .leaf .leaf) .leaf)
def lowerCut13 : CAP.Bernstein.Tree := (.split 1 (.split 2 .leaf .leaf) .leaf)
def upperCut15 : CAP.Bernstein.Tree := (.split 1 (.split 2 .leaf .leaf) .leaf)
def lowerCut15 : CAP.Bernstein.Tree := (.split 1 (.split 2 (.split 2 .leaf .leaf) .leaf) .leaf)
def upperCut16 : CAP.Bernstein.Tree := (.split 1 (.split 2 (.split 1 .leaf .leaf) .leaf) .leaf)
def lowerCut16 : CAP.Bernstein.Tree := (.split 1 (.split 2 (.split 2 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf)) .leaf) .leaf)
def upperCut17 : CAP.Bernstein.Tree := (.split 1 (.split 2 (.split 1 .leaf .leaf) .leaf) .leaf)
def lowerCut17 : CAP.Bernstein.Tree := (.split 1 (.split 2 (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) .leaf) .leaf)

structure CorrectNine : Prop extends Outside where
  low8 : checked 8 9 18 (smallRoot 8 9 panel8 panel9) lowerCut8 = true
  high8 : checked 8 9 14 (largeRoot 8 9 panel8 panel9) upperCut8 = true
  low9 : checked 9 10 18 (smallRoot 9 10 panel9 panel10) lowerCut9 = true
  high9 : checked 9 10 14 (largeRoot 9 10 panel9 panel10) upperCut9 = true
  low10 : checked 10 11 18 (smallRoot 10 11 panel10 panel11) lowerCut10 = true
  high10 : checked 10 11 14 (largeRoot 10 11 panel10 panel11) upperCut10 = true
  low11 : checked 11 12 18 (smallRoot 11 12 panel11 panel12) lowerCut11 = true
  high11 : checked 11 12 14 (largeRoot 11 12 panel11 panel12) upperCut11 = true
  low12 : checked 12 13 18 (smallRoot 12 13 panel12 panel13) lowerCut12 = true
  high12 : checked 12 13 14 (largeRoot 12 13 panel12 panel13) upperCut12 = true
  low13 : checked 13 14 18 (smallRoot 13 14 panel13 panel14) lowerCut13 = true
  high13 : checked 13 14 14 (largeRoot 13 14 panel13 panel14) upperCut13 = true
  low15 : checked 15 16 18 (smallRoot 15 16 panel15 panel16) lowerCut15 = true
  high15 : checked 15 16 14 (largeRoot 15 16 panel15 panel16) upperCut15 = true
  low16 : checked 16 17 18 (smallRoot 16 17 panel16 panel17) lowerCut16 = true
  high16 : checked 16 17 14 (largeRoot 16 17 panel16 panel17) upperCut16 = true
  low17 : checked 17 18 18 (smallRoot 17 18 panel17 panel18) lowerCut17 = true
  high17 : checked 17 18 14 (largeRoot 17 18 panel17 panel18) upperCut17 = true

structure CorrectTen : Prop extends CorrectNine where
  low14 : checked 14 15 18 (smallRoot 14 15 panel14 panel15) lowerCut14 = true
  high14 : checked 14 15 14 (largeRoot 14 15 panel14 panel15) upperCut14 = true

theorem CorrectTen.complete (d : CorrectTen) (i j : Fin 19) : Band i j := by
  intro h
  have lo := first_index i h.left
  have hi := h.next
  rcases index_cases i j hi lo with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : j = 9 := Fin.ext hi.symm
    subst j
    exact proved valid8 valid9 d.low8 d.high8 h
  · have eq : j = 10 := Fin.ext hi.symm
    subst j
    exact proved valid9 valid10 d.low9 d.high9 h
  · have eq : j = 11 := Fin.ext hi.symm
    subst j
    exact proved valid10 valid11 d.low10 d.high10 h
  · have eq : j = 12 := Fin.ext hi.symm
    subst j
    exact proved valid11 valid12 d.low11 d.high11 h
  · have eq : j = 13 := Fin.ext hi.symm
    subst j
    exact proved valid12 valid13 d.low12 d.high12 h
  · have eq : j = 14 := Fin.ext hi.symm
    subst j
    exact proved valid13 valid14 d.low13 d.high13 h
  · have eq : j = 15 := Fin.ext hi.symm
    subst j
    exact proved valid14 valid15 d.low14 d.high14 h
  · have eq : j = 16 := Fin.ext hi.symm
    subst j
    exact proved valid15 valid16 d.low15 d.high15 h
  · have eq : j = 17 := Fin.ext hi.symm
    subst j
    exact proved valid16 valid17 d.low16 d.high16 h
  · have eq : j = 18 := Fin.ext hi.symm
    subst j
    exact proved valid17 valid18 d.low17 d.high17 h

theorem CorrectTen.folded (d : CorrectTen) : Folded :=
  ⟨d.zero,d.both,fun i j h x y z hb hy _ => d.complete i j h x y z hb hy⟩

#print axioms CorrectTen.complete
#print axioms CorrectTen.folded
end Thomson18.Marked.Special
