import T18.GraphBoundsMarkedUnary
import T18.GraphBoundsMarkedPair12
import T18.GraphBoundsMarkedBreak
import T18.GraphBoundsMarkedCuts

noncomputable section
namespace Thomson18.Marked.Special
open CAP CAP.Bernstein Crossing
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Wordupper11

noncomputable def wordA : ℤ := closed_int% (Frozen.num (paramsC 11 12 14) (Swap.fastLeft (endpoint 11) panel11))
theorem checkedA : Frozen.num (paramsC 11 12 14) (Swap.fastLeft (endpoint 11) panel11) = wordA := by decide +kernel
theorem checkedB : Frozen.num (paramsC 11 12 14) (Swap.fastLeft (endpoint 12) panel12) = Wordupper12.wordA := Wordupper12.checkedA

end Wordupper11

theorem upper11 : checked 11 12 14 (largeRoot 11 12 panel11 panel12) upperCut11 = true := by
  apply Frozen.sound (Swap.hi_eq 11 12 panel11 panel12)
  simp only [Frozen.test,Swap.hi,Swap.top,side,combine,Frozen.num_add,Frozen.num_mul,
    Wordupper11.checkedA,Wordupper11.checkedB]
  decide +kernel
#print axioms upper11

namespace Wordlower11

noncomputable def wordAx : ℤ := closed_int% (Frozen.num (paramsC 11 12 18) (Swap.on (endpoint 11) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okAx : Frozen.num (paramsC 11 12 18) (Swap.on (endpoint 11) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordAx := by decide +kernel

noncomputable def wordAy : ℤ := closed_int% (Frozen.num (paramsC 11 12 18) (Swap.on (endpoint 11) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okAy : Frozen.num (paramsC 11 12 18) (Swap.on (endpoint 11) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordAy := by decide +kernel

noncomputable def wordAz : ℤ := closed_int% (Frozen.num (paramsC 11 12 18) (Swap.on (endpoint 11) (R.onevar 1) (R.onevar 2) (R.onevar 0)))
theorem okAz : Frozen.num (paramsC 11 12 18) (Swap.on (endpoint 11) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = wordAz := by decide +kernel

noncomputable def wordAd : ℤ := closed_int% (Frozen.num (paramsC 11 12 18) (Box12.Cache.correction (endpoint 11) panel11.patch panel11.patch panel11.patch))
theorem okAd : Frozen.num (paramsC 11 12 18) (Box12.Cache.correction (endpoint 11) panel11.patch panel11.patch panel11.patch) = wordAd := by decide +kernel

noncomputable def wordAr : ℤ := closed_int% (Frozen.num (paramsC 11 12 18) (extRe (endpoint 11) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okAr : Frozen.num (paramsC 11 12 18) (extRe (endpoint 11) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordAr := by decide +kernel

noncomputable def wordAs : ℤ := closed_int% (Frozen.num (paramsC 11 12 18) (extRe (endpoint 11) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okAs : Frozen.num (paramsC 11 12 18) (extRe (endpoint 11) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordAs := by decide +kernel

noncomputable def wordAi : ℤ := closed_int% (Frozen.num (paramsC 11 12 18) (extIm (endpoint 11) (R.onevar 0) (R.onevar 1) (R.onevar 2)))
theorem okAi : Frozen.num (paramsC 11 12 18) (extIm (endpoint 11) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = wordAi := by decide +kernel

noncomputable def wordAj : ℤ := closed_int% (Frozen.num (paramsC 11 12 18) (extIm (endpoint 11) (R.onevar 0) (R.onevar 2) (R.onevar 1)))
theorem okAj : Frozen.num (paramsC 11 12 18) (extIm (endpoint 11) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = wordAj := by decide +kernel
theorem okBx : Frozen.num (paramsC 11 12 18) (Swap.on (endpoint 12) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower12.wordAx := Wordlower12.okAx
theorem okBy : Frozen.num (paramsC 11 12 18) (Swap.on (endpoint 12) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower12.wordAy := Wordlower12.okAy
theorem okBz : Frozen.num (paramsC 11 12 18) (Swap.on (endpoint 12) (R.onevar 1) (R.onevar 2) (R.onevar 0)) = Wordlower12.wordAz := Wordlower12.okAz
theorem okBd : Frozen.num (paramsC 11 12 18) (Box12.Cache.correction (endpoint 12) panel12.patch panel12.patch panel12.patch) = Wordlower12.wordAd := Wordlower12.okAd
theorem okBr : Frozen.num (paramsC 11 12 18) (extRe (endpoint 12) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower12.wordAr := Wordlower12.okAr
theorem okBs : Frozen.num (paramsC 11 12 18) (extRe (endpoint 12) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower12.wordAs := Wordlower12.okAs
theorem okBi : Frozen.num (paramsC 11 12 18) (extIm (endpoint 12) (R.onevar 0) (R.onevar 1) (R.onevar 2)) = Wordlower12.wordAi := Wordlower12.okAi
theorem okBj : Frozen.num (paramsC 11 12 18) (extIm (endpoint 12) (R.onevar 0) (R.onevar 2) (R.onevar 1)) = Wordlower12.wordAj := Wordlower12.okAj

end Wordlower11

theorem lower11 : checked 11 12 18 (smallRoot 11 12 panel11 panel12) lowerCut11 = true := by
  apply Frozen.sound (Swap.lo_eq 11 12 panel11 panel12)
  simp only [Frozen.test,Swap.lo,Swap.top,side,combine,Swap.fastLeft,Swap.outer,rhs,
    Frozen.num_add,Frozen.num_mul,Frozen.sub_num,Frozen.neg_num,
    Wordlower11.okAx,Wordlower11.okAy,Wordlower11.okAz,Wordlower11.okAd,
    Wordlower11.okAr,Wordlower11.okAs,Wordlower11.okAi,Wordlower11.okAj,
    Wordlower11.okBx,Wordlower11.okBy,Wordlower11.okBz,Wordlower11.okBd,
    Wordlower11.okBr,Wordlower11.okBs,Wordlower11.okBi,Wordlower11.okBj]
  decide +kernel
#print axioms lower11

theorem common11 : Band 11 12 := proved valid11 valid12 lower11 upper11
#print axioms common11
end Thomson18.Marked.Special

/-! The remaining common intervals and the lateral checks. -/
namespace Thomson18.Marked.Special.Exterior
structure Common6 : Prop where
  lateral : Lateral
  low8 : checked 8 9 18 (smallRoot 8 9 panel8 panel9) lowerCut8 = true
  high8 : checked 8 9 14 (largeRoot 8 9 panel8 panel9) upperCut8 = true
  low9 : checked 9 10 18 (smallRoot 9 10 panel9 panel10) lowerCut9 = true
  high9 : checked 9 10 14 (largeRoot 9 10 panel9 panel10) upperCut9 = true
  low10 : checked 10 11 18 (smallRoot 10 11 panel10 panel11) lowerCut10 = true
  high10 : checked 10 11 14 (largeRoot 10 11 panel10 panel11) upperCut10 = true
  low15 : checked 15 16 18 (smallRoot 15 16 panel15 panel16) lowerCut15 = true
  high15 : checked 15 16 14 (largeRoot 15 16 panel15 panel16) upperCut15 = true
  low16 : checked 16 17 18 (smallRoot 16 17 panel16 panel17) lowerCut16 = true
  high16 : checked 16 17 14 (largeRoot 16 17 panel16 panel17) upperCut16 = true
  low17 : checked 17 18 18 (smallRoot 17 18 panel17 panel18) lowerCut17 = true
  high17 : checked 17 18 14 (largeRoot 17 18 panel17 panel18) upperCut17 = true

theorem Common6.folded (h : Common6) : Cell.Folded :=
  TreesOnly.folded ⟨h.lateral,
    ⟨h.low8,h.high8,
     h.low9,h.high9,
     h.low10,h.high10,
     lower11,upper11,
     lower12,upper12,
     lower13,upper13,
     h.low15,h.high15,
     h.low16,h.high16,
     h.low17,h.high17,
     lower14⟩⟩
#print axioms Common6.folded
end Thomson18.Marked.Special.Exterior
