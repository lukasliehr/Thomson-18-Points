import T18.DeleteJoin
import T18.DeleteDone.S064
import T18.DeleteAlign.S064
import T18.DeleteDone.S065
import T18.DeleteAlign.S065
import T18.DeleteDone.S066
import T18.DeleteAlign.S066
import T18.DeleteDone.S067
import T18.DeleteAlign.S067
import T18.DeleteDone.S068
import T18.DeleteAlign.S068
import T18.DeleteDone.S069
import T18.DeleteAlign.S069
import T18.DeleteDone.S070
import T18.DeleteAlign.S070
import T18.DeleteDone.S071
import T18.DeleteAlign.S071
import T18.DeleteDone.S072
import T18.DeleteAlign.S072
import T18.DeleteDone.S073
import T18.DeleteAlign.S073
import T18.DeleteDone.S074
import T18.DeleteAlign.S074
import T18.DeleteDone.S075
import T18.DeleteAlign.S075
import T18.DeleteDone.S076
import T18.DeleteAlign.S076
import T18.DeleteDone.S077
import T18.DeleteAlign.S077
import T18.DeleteDone.S078
import T18.DeleteAlign.S078
import T18.DeleteDone.S079
import T18.DeleteAlign.S079

/-! Forest segments 64 to 79 together. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.G04
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Graph :=
  (((((((((((((((Forest.Seg.S064.here ++ Forest.Seg.S065.here) ++ Forest.Seg.S066.here) ++ Forest.Seg.S067.here) ++ Forest.Seg.S068.here) ++ Forest.Seg.S069.here) ++ Forest.Seg.S070.here) ++ Forest.Seg.S071.here) ++ Forest.Seg.S072.here) ++ Forest.Seg.S073.here) ++ Forest.Seg.S074.here) ++ Forest.Seg.S075.here) ++ Forest.Seg.S076.here) ++ Forest.Seg.S077.here) ++ Forest.Seg.S078.here) ++ Forest.Seg.S079.here)
def rest : List Graph :=
  (((((((((((((((Forest.Seg.S064.todo ++ Forest.Seg.S065.todo) ++ Forest.Seg.S066.todo) ++ Forest.Seg.S067.todo) ++ Forest.Seg.S068.todo) ++ Forest.Seg.S069.todo) ++ Forest.Seg.S070.todo) ++ Forest.Seg.S071.todo) ++ Forest.Seg.S072.todo) ++ Forest.Seg.S073.todo) ++ Forest.Seg.S074.todo) ++ Forest.Seg.S075.todo) ++ Forest.Seg.S076.todo) ++ Forest.Seg.S077.todo) ++ Forest.Seg.S078.todo) ++ Forest.Seg.S079.todo)

theorem covered : Forest.Reduction keys rest :=
  (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append Forest.Seg.S064.local_ok Forest.Seg.S065.local_ok) Forest.Seg.S066.local_ok) Forest.Seg.S067.local_ok) Forest.Seg.S068.local_ok) Forest.Seg.S069.local_ok) Forest.Seg.S070.local_ok) Forest.Seg.S071.local_ok) Forest.Seg.S072.local_ok) Forest.Seg.S073.local_ok) Forest.Seg.S074.local_ok) Forest.Seg.S075.local_ok) Forest.Seg.S076.local_ok) Forest.Seg.S077.local_ok) Forest.Seg.S078.local_ok) Forest.Seg.S079.local_ok)

theorem completed : Done Whole.census rest :=
  (app (app (app (app (app (app (app (app (app (app (app (app (app (app (app Final.S064.completed Final.S065.completed) Final.S066.completed) Final.S067.completed) Final.S068.completed) Final.S069.completed) Final.S070.completed) Final.S071.completed) Final.S072.completed) Final.S073.completed) Final.S074.completed) Final.S075.completed) Final.S076.completed) Final.S077.completed) Final.S078.completed) Final.S079.completed)

theorem window : Window Generation.Layer18.dictionary 131072 163840 keys :=
  (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat Align.S064.window Align.S065.window) Align.S066.window) Align.S067.window) Align.S068.window) Align.S069.window) Align.S070.window) Align.S071.window) Align.S072.window) Align.S073.window) Align.S074.window) Align.S075.window) Align.S076.window) Align.S077.window) Align.S078.window) Align.S079.window)

#print axioms covered
#print axioms completed
#print axioms window
end Thomson18.Deletion.Images.Final.G04
