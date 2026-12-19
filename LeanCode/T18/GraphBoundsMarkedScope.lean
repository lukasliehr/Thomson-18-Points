import T18.GraphBoundsMarkedCode

/-! Remaining signed C03 tests. The ten common domains have been reduced
to twenty exact polynomial computations over the actual endpoint data. -/
noncomputable section
namespace Thomson18.Marked.Special
open Cell
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

structure Outside : Prop where
  zero : ∀ i j, Adjacent 0 i j → ∀ x y z, Chart i j x y z →
    Poly.dot y ≤ Poly.dot z → Poly.dot y ≤ 37/100 →
    ¬ Covers (otherCells i.val) x y z → 0 ≤ Poly.left i j x y z 0
  both : ∀ i j, Adjacent 1 i j → ∀ x y z, Chart i j x y z →
    Poly.dot y ≤ Poly.dot z → Poly.dot y ≤ 37/100 →
    ¬ Covers (otherCells i.val) x y z →
    twoSigns (Poly.left i j x y z 0) (Poly.right i j x y z 1)
      (det (Poly.dot y) (Poly.dot z) (Poly.dot x))

structure OpenNine : Prop extends Outside where
  low8 : checked 8 9 18 (smallRoot 8 9 panel8 panel9) lowerTree8 = true
  high8 : checked 8 9 14 (largeRoot 8 9 panel8 panel9) upperTree8 = true
  low9 : checked 9 10 18 (smallRoot 9 10 panel9 panel10) lowerTree9 = true
  high9 : checked 9 10 14 (largeRoot 9 10 panel9 panel10) upperTree9 = true
  low10 : checked 10 11 18 (smallRoot 10 11 panel10 panel11) lowerTree10 = true
  high10 : checked 10 11 14 (largeRoot 10 11 panel10 panel11) upperTree10 = true
  low11 : checked 11 12 18 (smallRoot 11 12 panel11 panel12) lowerTree11 = true
  high11 : checked 11 12 14 (largeRoot 11 12 panel11 panel12) upperTree11 = true
  low12 : checked 12 13 18 (smallRoot 12 13 panel12 panel13) lowerTree12 = true
  high12 : checked 12 13 14 (largeRoot 12 13 panel12 panel13) upperTree12 = true
  low13 : checked 13 14 18 (smallRoot 13 14 panel13 panel14) lowerTree13 = true
  high13 : checked 13 14 14 (largeRoot 13 14 panel13 panel14) upperTree13 = true
  low15 : checked 15 16 18 (smallRoot 15 16 panel15 panel16) lowerTree15 = true
  high15 : checked 15 16 14 (largeRoot 15 16 panel15 panel16) upperTree15 = true
  low16 : checked 16 17 18 (smallRoot 16 17 panel16 panel17) lowerTree16 = true
  high16 : checked 16 17 14 (largeRoot 16 17 panel16 panel17) upperTree16 = true
  low17 : checked 17 18 18 (smallRoot 17 18 panel17 panel18) lowerTree17 = true
  high17 : checked 17 18 14 (largeRoot 17 18 panel17 panel18) upperTree17 = true

structure OpenTen : Prop extends OpenNine where
  low14 : checked 14 15 18 (smallRoot 14 15 panel14 panel15) lowerTree14 = true
  high14 : checked 14 15 14 (largeRoot 14 15 panel14 panel15) upperTree14 = true

theorem first_index : ∀ i : Fin 19, (endpoint i).common = 1 → 8 ≤ i.val := by
  decide +kernel

theorem index_cases : ∀ i j : Fin 19, i.val + 1 = j.val → 8 ≤ i.val →
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide +kernel

theorem OpenTen.complete (d : OpenTen) (i j : Fin 19) : Band i j := by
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

theorem OpenTen.folded (d : OpenTen) : Folded :=
  ⟨d.zero,d.both,fun i j h x y z hb hy _ => d.complete i j h x y z hb hy⟩

#print axioms OpenTen.complete
#print axioms OpenTen.folded
end Thomson18.Marked.Special
