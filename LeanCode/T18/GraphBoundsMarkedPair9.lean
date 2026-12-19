import T18.GraphBoundsMarkedPair17
import T18.GraphBoundsMarkedUnary
import T18.GraphBoundsMarkedPair10
import T18.GraphBoundsMarkedBreak
import T18.GraphBoundsMarkedCuts

noncomputable section
namespace Thomson18.Marked.Special
open CAP CAP.Bernstein Crossing
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Wordupper9

noncomputable def wordA : ℤ := closed_int% (Frozen.num (paramsC 9 10 14) (Swap.fastLeft (endpoint 9) panel9))
theorem checkedA : Frozen.num (paramsC 9 10 14) (Swap.fastLeft (endpoint 9) panel9) = wordA := by decide +kernel
theorem checkedB : Frozen.num (paramsC 9 10 14) (Swap.fastLeft (endpoint 10) panel10) = Wordupper10.wordA := Wordupper10.checkedA

end Wordupper9

theorem upper9 : checked 9 10 14 (largeRoot 9 10 panel9 panel10) upperCut9 = true := by
  apply Frozen.sound (Swap.hi_eq 9 10 panel9 panel10)
  simp only [Frozen.test,Swap.hi,Swap.top,side,combine,Frozen.num_add,Frozen.num_mul,
    Wordupper9.checkedA,Wordupper9.checkedB]
  decide +kernel
#print axioms upper9

namespace Wordlower9

noncomputable def wordAx : ℤ := closed_int% (Frozen.num (paramsC 9 10 18) (Swap.on (endpoint 9) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okAx : Frozen.num (paramsC 9 10 18) (Swap.on (endpoint 9) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordAx := by decide +kernel

noncomputable def wordAy : ℤ := closed_int% (Frozen.num (paramsC 9 10 18) (Swap.on (endpoint 9) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okAy : Frozen.num (paramsC 9 10 18) (Swap.on (endpoint 9) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordAy := by decide +kernel

noncomputable def wordAz : ℤ := closed_int% (Frozen.num (paramsC 9 10 18) (Swap.on (endpoint 9) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem okAz : Frozen.num (paramsC 9 10 18) (Swap.on (endpoint 9) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = wordAz := by decide +kernel

noncomputable def wordAd : ℤ := closed_int% (Frozen.num (paramsC 9 10 18) (Box12.Cache.correction (endpoint 9) panel9.patch panel9.patch panel9.patch))
theorem okAd : Frozen.num (paramsC 9 10 18) (Box12.Cache.correction (endpoint 9) panel9.patch panel9.patch panel9.patch) = wordAd := by decide +kernel

noncomputable def wordAr : ℤ := closed_int% (Frozen.num (paramsC 9 10 18) (extRe (endpoint 9) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okAr : Frozen.num (paramsC 9 10 18) (extRe (endpoint 9) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordAr := by decide +kernel

noncomputable def wordAs : ℤ := closed_int% (Frozen.num (paramsC 9 10 18) (extRe (endpoint 9) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okAs : Frozen.num (paramsC 9 10 18) (extRe (endpoint 9) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordAs := by decide +kernel

noncomputable def wordAi : ℤ := closed_int% (Frozen.num (paramsC 9 10 18) (extIm (endpoint 9) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okAi : Frozen.num (paramsC 9 10 18) (extIm (endpoint 9) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordAi := by decide +kernel

noncomputable def wordAj : ℤ := closed_int% (Frozen.num (paramsC 9 10 18) (extIm (endpoint 9) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okAj : Frozen.num (paramsC 9 10 18) (extIm (endpoint 9) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordAj := by decide +kernel
theorem okBx : Frozen.num (paramsC 9 10 18) (Swap.on (endpoint 10) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower10.wordAx := Wordlower10.okAx
theorem okBy : Frozen.num (paramsC 9 10 18) (Swap.on (endpoint 10) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower10.wordAy := Wordlower10.okAy
theorem okBz : Frozen.num (paramsC 9 10 18) (Swap.on (endpoint 10) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = Wordlower10.wordAz := Wordlower10.okAz
theorem okBd : Frozen.num (paramsC 9 10 18) (Box12.Cache.correction (endpoint 10) panel10.patch panel10.patch panel10.patch) = Wordlower10.wordAd := Wordlower10.okAd
theorem okBr : Frozen.num (paramsC 9 10 18) (extRe (endpoint 10) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower10.wordAr := Wordlower10.okAr
theorem okBs : Frozen.num (paramsC 9 10 18) (extRe (endpoint 10) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower10.wordAs := Wordlower10.okAs
theorem okBi : Frozen.num (paramsC 9 10 18) (extIm (endpoint 10) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower10.wordAi := Wordlower10.okAi
theorem okBj : Frozen.num (paramsC 9 10 18) (extIm (endpoint 10) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower10.wordAj := Wordlower10.okAj

end Wordlower9

theorem lower9 : checked 9 10 18 (smallRoot 9 10 panel9 panel10) lowerCut9 = true := by
  apply Frozen.sound (Swap.lo_eq 9 10 panel9 panel10)
  simp only [Frozen.test,Swap.lo,Swap.top,side,combine,Swap.fastLeft,Swap.outer,rhs,
    Frozen.num_add,Frozen.num_mul,Frozen.sub_num,Frozen.neg_num,
    Wordlower9.okAx,Wordlower9.okAy,Wordlower9.okAz,Wordlower9.okAd,
    Wordlower9.okAr,Wordlower9.okAs,Wordlower9.okAi,Wordlower9.okAj,
    Wordlower9.okBx,Wordlower9.okBy,Wordlower9.okBz,Wordlower9.okBd,
    Wordlower9.okBr,Wordlower9.okBs,Wordlower9.okBi,Wordlower9.okBj]
  decide +kernel
#print axioms lower9

theorem common9 : Band 9 10 := proved valid9 valid10 lower9 upper9
#print axioms common9
end Thomson18.Marked.Special

/-! The remaining common intervals and the lateral checks. -/
namespace Thomson18.Marked.Special.Exterior
structure Common1 : Prop where
  lateral : Lateral
  low8 : checked 8 9 18 (smallRoot 8 9 panel8 panel9) lowerCut8 = true
  high8 : checked 8 9 14 (largeRoot 8 9 panel8 panel9) upperCut8 = true

theorem Common1.folded (h : Common1) : Cell.Folded :=
  TreesOnly.folded ⟨h.lateral,
    ⟨h.low8,h.high8,
     lower9,upper9,
     lower10,upper10,
     lower11,upper11,
     lower12,upper12,
     lower13,upper13,
     lower15,upper15,
     lower16,upper16,
     lower17,upper17,
     lower14⟩⟩
#print axioms Common1.folded
end Thomson18.Marked.Special.Exterior
