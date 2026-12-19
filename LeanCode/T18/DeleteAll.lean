import T18.DrawingEmbedLayer18
import T18.DeleteGroup.G00
import T18.DeleteGroup.G01
import T18.DeleteGroup.G02
import T18.DeleteGroup.G03
import T18.DeleteGroup.G04
import T18.DeleteGroup.G05
import T18.DeleteGroup.G06
import T18.DeleteGroup.G07
import T18.DeleteGroup.G08
import T18.DeleteGroup.G09
import T18.DeleteGroup.G10
import T18.DeleteGroup.G11
import T18.DeleteGroup.G12

/-! Every order-18 root of the generation bank is dead, or its preferred deletion
walks end in the census, a cut pair or a coarse price. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Graph :=
  ((((((((((((G00.keys ++ G01.keys) ++ G02.keys) ++ G03.keys) ++ G04.keys) ++ G05.keys) ++ G06.keys) ++ G07.keys) ++ G08.keys) ++ G09.keys) ++ G10.keys) ++ G11.keys) ++ G12.keys)
def rest : List Graph :=
  ((((((((((((G00.rest ++ G01.rest) ++ G02.rest) ++ G03.rest) ++ G04.rest) ++ G05.rest) ++ G06.rest) ++ G07.rest) ++ G08.rest) ++ G09.rest) ++ G10.rest) ++ G11.rest) ++ G12.rest)

theorem covered : Forest.Reduction keys rest :=
  (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append G00.covered G01.covered) G02.covered) G03.covered) G04.covered) G05.covered) G06.covered) G07.covered) G08.covered) G09.covered) G10.covered) G11.covered) G12.covered)

theorem completed : Done Whole.census rest :=
  (app (app (app (app (app (app (app (app (app (app (app (app G00.completed G01.completed) G02.completed) G03.completed) G04.completed) G05.completed) G06.completed) G07.completed) G08.completed) G09.completed) G10.completed) G11.completed) G12.completed)

theorem window : Window Generation.Layer18.dictionary 0 421568 keys :=
  (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat G00.window G01.window) G02.window) G03.window) G04.window) G05.window) G06.window) G07.window) G08.window) G09.window) G10.window) G11.window) G12.window)

theorem nothing_left : Refine.Walks Whole.census
    (Funded.Ordered.remaining ((Generation.Layer18.dictionary.list.map plain).drop 421568)) := by
  have e : (Generation.Layer18.dictionary.list.map plain).drop 421568 = [] :=
    List.drop_eq_nil_of_le (le_of_eq Generation.Layer18.count)
  rw [e]
  have empty : Funded.Ordered.remaining ([] : List Graph) = [] := by decide +kernel
  rw [empty]
  intro g hg
  exact absurd hg List.not_mem_nil

/-- The complete graph traversal: generation through order 18 and the deletion walks. -/
theorem traversal : Cover.Traversal Whole.census :=
  from_bank window covered completed Generation.Layer18.reached nothing_left

#print axioms covered
#print axioms completed
#print axioms window
#print axioms traversal
end Thomson18.Deletion.Images.Final
