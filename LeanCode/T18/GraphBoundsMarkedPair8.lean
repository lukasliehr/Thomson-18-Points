import T18.GraphBoundsMarkedUnary
import T18.GraphBoundsMarkedPair9
import T18.GraphBoundsMarkedBreak
import T18.GraphBoundsMarkedCuts

noncomputable section
namespace Thomson18.Marked.Special
open CAP CAP.Bernstein Crossing
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Wordupper8

noncomputable def wordA : ℤ := closed_int% (Frozen.num (paramsC 8 9 14) (Swap.fastLeft (endpoint 8) panel8))
theorem checkedA : Frozen.num (paramsC 8 9 14) (Swap.fastLeft (endpoint 8) panel8) = wordA := by decide +kernel
theorem checkedB : Frozen.num (paramsC 8 9 14) (Swap.fastLeft (endpoint 9) panel9) = Wordupper9.wordA := Wordupper9.checkedA

end Wordupper8

theorem upper8 : checked 8 9 14 (largeRoot 8 9 panel8 panel9) upperCut8 = true := by
  apply Frozen.sound (Swap.hi_eq 8 9 panel8 panel9)
  simp only [Frozen.test,Swap.hi,Swap.top,side,combine,Frozen.num_add,Frozen.num_mul,
    Wordupper8.checkedA,Wordupper8.checkedB]
  decide +kernel
#print axioms upper8

namespace Wordlower8

noncomputable def wordAx : ℤ := closed_int% (Frozen.num (paramsC 8 9 18) (Swap.on (endpoint 8) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okAx : Frozen.num (paramsC 8 9 18) (Swap.on (endpoint 8) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordAx := by decide +kernel

noncomputable def wordAy : ℤ := closed_int% (Frozen.num (paramsC 8 9 18) (Swap.on (endpoint 8) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okAy : Frozen.num (paramsC 8 9 18) (Swap.on (endpoint 8) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordAy := by decide +kernel

noncomputable def wordAz : ℤ := closed_int% (Frozen.num (paramsC 8 9 18) (Swap.on (endpoint 8) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem okAz : Frozen.num (paramsC 8 9 18) (Swap.on (endpoint 8) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = wordAz := by decide +kernel

noncomputable def wordAd : ℤ := closed_int% (Frozen.num (paramsC 8 9 18) (Box12.Cache.correction (endpoint 8) panel8.patch panel8.patch panel8.patch))
theorem okAd : Frozen.num (paramsC 8 9 18) (Box12.Cache.correction (endpoint 8) panel8.patch panel8.patch panel8.patch) = wordAd := by decide +kernel

noncomputable def wordAr : ℤ := closed_int% (Frozen.num (paramsC 8 9 18) (extRe (endpoint 8) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okAr : Frozen.num (paramsC 8 9 18) (extRe (endpoint 8) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordAr := by decide +kernel

noncomputable def wordAs : ℤ := closed_int% (Frozen.num (paramsC 8 9 18) (extRe (endpoint 8) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okAs : Frozen.num (paramsC 8 9 18) (extRe (endpoint 8) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordAs := by decide +kernel

noncomputable def wordAi : ℤ := closed_int% (Frozen.num (paramsC 8 9 18) (extIm (endpoint 8) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okAi : Frozen.num (paramsC 8 9 18) (extIm (endpoint 8) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordAi := by decide +kernel

noncomputable def wordAj : ℤ := closed_int% (Frozen.num (paramsC 8 9 18) (extIm (endpoint 8) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okAj : Frozen.num (paramsC 8 9 18) (extIm (endpoint 8) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordAj := by decide +kernel
theorem okBx : Frozen.num (paramsC 8 9 18) (Swap.on (endpoint 9) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower9.wordAx := Wordlower9.okAx
theorem okBy : Frozen.num (paramsC 8 9 18) (Swap.on (endpoint 9) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower9.wordAy := Wordlower9.okAy
theorem okBz : Frozen.num (paramsC 8 9 18) (Swap.on (endpoint 9) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = Wordlower9.wordAz := Wordlower9.okAz
theorem okBd : Frozen.num (paramsC 8 9 18) (Box12.Cache.correction (endpoint 9) panel9.patch panel9.patch panel9.patch) = Wordlower9.wordAd := Wordlower9.okAd
theorem okBr : Frozen.num (paramsC 8 9 18) (extRe (endpoint 9) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower9.wordAr := Wordlower9.okAr
theorem okBs : Frozen.num (paramsC 8 9 18) (extRe (endpoint 9) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower9.wordAs := Wordlower9.okAs
theorem okBi : Frozen.num (paramsC 8 9 18) (extIm (endpoint 9) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower9.wordAi := Wordlower9.okAi
theorem okBj : Frozen.num (paramsC 8 9 18) (extIm (endpoint 9) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower9.wordAj := Wordlower9.okAj

end Wordlower8

theorem lower8 : checked 8 9 18 (smallRoot 8 9 panel8 panel9) lowerCut8 = true := by
  apply Frozen.sound (Swap.lo_eq 8 9 panel8 panel9)
  simp only [Frozen.test,Swap.lo,Swap.top,side,combine,Swap.fastLeft,Swap.outer,rhs,
    Frozen.num_add,Frozen.num_mul,Frozen.sub_num,Frozen.neg_num,
    Wordlower8.okAx,Wordlower8.okAy,Wordlower8.okAz,Wordlower8.okAd,
    Wordlower8.okAr,Wordlower8.okAs,Wordlower8.okAi,Wordlower8.okAj,
    Wordlower8.okBx,Wordlower8.okBy,Wordlower8.okBz,Wordlower8.okBd,
    Wordlower8.okBr,Wordlower8.okBs,Wordlower8.okBi,Wordlower8.okBj]
  decide +kernel
#print axioms lower8

theorem common8 : Band 8 9 := proved valid8 valid9 lower8 upper8
#print axioms common8
end Thomson18.Marked.Special

/-! The remaining common intervals and the lateral checks. -/
namespace Thomson18.Marked.Special.Exterior
structure Common0 : Prop where
  lateral : Lateral

theorem Common0.folded (h : Common0) : Cell.Folded :=
  TreesOnly.folded ⟨h.lateral,
    ⟨lower8,upper8,
     lower9,upper9,
     lower10,upper10,
     lower11,upper11,
     lower12,upper12,
     lower13,upper13,
     lower15,upper15,
     lower16,upper16,
     lower17,upper17,
     lower14⟩⟩
#print axioms Common0.folded
end Thomson18.Marked.Special.Exterior
