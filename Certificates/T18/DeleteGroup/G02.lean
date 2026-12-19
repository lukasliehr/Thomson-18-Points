import T18.DeleteJoin
import T18.DeleteDone.S032
import T18.DeleteAlign.S032
import T18.DeleteDone.S033
import T18.DeleteAlign.S033
import T18.DeleteDone.S034
import T18.DeleteAlign.S034
import T18.DeleteDone.S035
import T18.DeleteAlign.S035
import T18.DeleteDone.S036
import T18.DeleteAlign.S036
import T18.DeleteDone.S037
import T18.DeleteAlign.S037
import T18.DeleteDone.S038
import T18.DeleteAlign.S038
import T18.DeleteDone.S039
import T18.DeleteAlign.S039
import T18.DeleteDone.S040
import T18.DeleteAlign.S040
import T18.DeleteDone.S041
import T18.DeleteAlign.S041
import T18.DeleteDone.S042
import T18.DeleteAlign.S042
import T18.DeleteDone.S043
import T18.DeleteAlign.S043
import T18.DeleteDone.S044
import T18.DeleteAlign.S044
import T18.DeleteDone.S045
import T18.DeleteAlign.S045
import T18.DeleteDone.S046
import T18.DeleteAlign.S046
import T18.DeleteDone.S047
import T18.DeleteAlign.S047

/-! Forest segments 32 to 47 together. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.G02
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Graph :=
  (((((((((((((((Forest.Seg.S032.here ++ Forest.Seg.S033.here) ++ Forest.Seg.S034.here) ++ Forest.Seg.S035.here) ++ Forest.Seg.S036.here) ++ Forest.Seg.S037.here) ++ Forest.Seg.S038.here) ++ Forest.Seg.S039.here) ++ Forest.Seg.S040.here) ++ Forest.Seg.S041.here) ++ Forest.Seg.S042.here) ++ Forest.Seg.S043.here) ++ Forest.Seg.S044.here) ++ Forest.Seg.S045.here) ++ Forest.Seg.S046.here) ++ Forest.Seg.S047.here)
def rest : List Graph :=
  (((((((((((((((Forest.Seg.S032.todo ++ Forest.Seg.S033.todo) ++ Forest.Seg.S034.todo) ++ Forest.Seg.S035.todo) ++ Forest.Seg.S036.todo) ++ Forest.Seg.S037.todo) ++ Forest.Seg.S038.todo) ++ Forest.Seg.S039.todo) ++ Forest.Seg.S040.todo) ++ Forest.Seg.S041.todo) ++ Forest.Seg.S042.todo) ++ Forest.Seg.S043.todo) ++ Forest.Seg.S044.todo) ++ Forest.Seg.S045.todo) ++ Forest.Seg.S046.todo) ++ Forest.Seg.S047.todo)

theorem covered : Forest.Reduction keys rest :=
  (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append Forest.Seg.S032.local_ok Forest.Seg.S033.local_ok) Forest.Seg.S034.local_ok) Forest.Seg.S035.local_ok) Forest.Seg.S036.local_ok) Forest.Seg.S037.local_ok) Forest.Seg.S038.local_ok) Forest.Seg.S039.local_ok) Forest.Seg.S040.local_ok) Forest.Seg.S041.local_ok) Forest.Seg.S042.local_ok) Forest.Seg.S043.local_ok) Forest.Seg.S044.local_ok) Forest.Seg.S045.local_ok) Forest.Seg.S046.local_ok) Forest.Seg.S047.local_ok)

theorem completed : Done Whole.census rest :=
  (app (app (app (app (app (app (app (app (app (app (app (app (app (app (app Final.S032.completed Final.S033.completed) Final.S034.completed) Final.S035.completed) Final.S036.completed) Final.S037.completed) Final.S038.completed) Final.S039.completed) Final.S040.completed) Final.S041.completed) Final.S042.completed) Final.S043.completed) Final.S044.completed) Final.S045.completed) Final.S046.completed) Final.S047.completed)

theorem window : Window Generation.Layer18.dictionary 65536 98304 keys :=
  (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat Align.S032.window Align.S033.window) Align.S034.window) Align.S035.window) Align.S036.window) Align.S037.window) Align.S038.window) Align.S039.window) Align.S040.window) Align.S041.window) Align.S042.window) Align.S043.window) Align.S044.window) Align.S045.window) Align.S046.window) Align.S047.window)

#print axioms covered
#print axioms completed
#print axioms window
end Thomson18.Deletion.Images.Final.G02
