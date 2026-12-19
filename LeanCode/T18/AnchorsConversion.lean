import T18.AnchorsMatch0
import T18.AnchorsMatch1
import T18.AnchorsMatch2
import T18.AnchorsMatch3

/-! # The four cap comparisons of C02

The three exact tables are positive multiples of the structural record polynomial and the
fourth, rounded table is a coefficientwise lower bound of the interpolated polynomial plus
the Cauchy penalty.  All four are kernel evaluations of the mirrored polynomial of
`T18/AnchorsReflRecord.lean`. -/
namespace Thomson18.Anchors

theorem conversion : Conversion := ⟨match0, match1, match2, match3⟩

#print axioms conversion
end Thomson18.Anchors
