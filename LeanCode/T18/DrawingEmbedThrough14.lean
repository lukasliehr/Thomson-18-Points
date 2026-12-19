import T18.DrawingEmbedResume
import T18.DrawingEmbedThrough13
import T18.DrawingEmbedThrough14Part00
import T18.DrawingEmbedThrough14Part01
import T18.DrawingEmbedThrough14Part02
import T18.DrawingEmbedThrough14Part03
import T18.DrawingEmbedThrough14Part04
noncomputable section
namespace Thomson18.Generation.Through14
open _root_.Thomson18.Generation.Packed
open _root_.Thomson18.Generation.Packed.Wire
set_option autoImplicit false
set_option maxErrors 3
set_option maxHeartbeats 14000000
set_option maxRecDepth 26000


/-- Complete set of 313 sources and all 24216 legal cut replies. -/
noncomputable def sources : List Item := ((((items0 ++ (items1 ++ items2)) ++ (items3 ++ (items4 ++ items5))) ++ ((items6 ++ (items7 ++ items8)) ++ ((items9 ++ items10) ++ (items11 ++ items12)))) ++ (((items13 ++ (items14 ++ items15)) ++ ((items16 ++ items17) ++ (items18 ++ items19))) ++ ((items20 ++ (items21 ++ items22)) ++ ((items23 ++ items24) ++ (items25 ++ items26)))))

theorem accepted : Checked dictionary 13 sources := (Checked.concat (Checked.concat (Checked.concat (Checked.concat validItems0 (Checked.concat validItems1 validItems2)) (Checked.concat validItems3 (Checked.concat validItems4 validItems5))) (Checked.concat (Checked.concat validItems6 (Checked.concat validItems7 validItems8)) (Checked.concat (Checked.concat validItems9 validItems10) (Checked.concat validItems11 validItems12)))) (Checked.concat (Checked.concat (Checked.concat validItems13 (Checked.concat validItems14 validItems15)) (Checked.concat (Checked.concat validItems16 validItems17) (Checked.concat validItems18 validItems19))) (Checked.concat (Checked.concat validItems20 (Checked.concat validItems21 validItems22)) (Checked.concat (Checked.concat validItems23 validItems24) (Checked.concat validItems25 validItems26)))))

theorem inputs : (sources.map fun x => plain x.key) = Through13.frontier := by decide +kernel

theorem covered : Covers 14 frontier :=
  accepted.cover (by decide) (by decide) valid layouts (inputs.symm ▸ Through13.covered)

theorem reached : Priority.Reached 14 frontier :=
  Orders.reached_of_cover (by decide) (by decide) covered

abbrev Remaining (xs : List Whole.Block) := Orders.Remaining 14 frontier xs

theorem traversal {xs : List Whole.Block} (h : Remaining xs) : Cover.Traversal xs :=
  Orders.finish (by decide) (by decide) reached h

abbrev Suffix (roots : List Graph) := Orders.Tail 14 frontier roots

theorem generate {roots : List Graph} (h : Suffix roots) : Priority.Reached 18 roots :=
  Orders.Tail.finish h (by decide) (by decide) reached

#print axioms generate
#print axioms covered
#print axioms traversal
end Thomson18.Generation.Through14
