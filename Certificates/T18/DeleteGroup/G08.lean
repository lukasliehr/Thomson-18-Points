import T18.DeleteJoin
import T18.DeleteDone.S128
import T18.DeleteAlign.S128
import T18.DeleteDone.S129
import T18.DeleteAlign.S129
import T18.DeleteDone.S130
import T18.DeleteAlign.S130
import T18.DeleteDone.S131
import T18.DeleteAlign.S131
import T18.DeleteDone.S132
import T18.DeleteAlign.S132
import T18.DeleteDone.S133
import T18.DeleteAlign.S133
import T18.DeleteDone.S134
import T18.DeleteAlign.S134
import T18.DeleteDone.S135
import T18.DeleteAlign.S135
import T18.DeleteDone.S136
import T18.DeleteAlign.S136
import T18.DeleteDone.S137
import T18.DeleteAlign.S137
import T18.DeleteDone.S138
import T18.DeleteAlign.S138
import T18.DeleteDone.S139
import T18.DeleteAlign.S139
import T18.DeleteDone.S140
import T18.DeleteAlign.S140
import T18.DeleteDone.S141
import T18.DeleteAlign.S141
import T18.DeleteDone.S142
import T18.DeleteAlign.S142
import T18.DeleteDone.S143
import T18.DeleteAlign.S143

/-! Forest segments 128 to 143 together. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.G08
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Graph :=
  (((((((((((((((Forest.Seg.S128.here ++ Forest.Seg.S129.here) ++ Forest.Seg.S130.here) ++ Forest.Seg.S131.here) ++ Forest.Seg.S132.here) ++ Forest.Seg.S133.here) ++ Forest.Seg.S134.here) ++ Forest.Seg.S135.here) ++ Forest.Seg.S136.here) ++ Forest.Seg.S137.here) ++ Forest.Seg.S138.here) ++ Forest.Seg.S139.here) ++ Forest.Seg.S140.here) ++ Forest.Seg.S141.here) ++ Forest.Seg.S142.here) ++ Forest.Seg.S143.here)
def rest : List Graph :=
  (((((((((((((((Forest.Seg.S128.todo ++ Forest.Seg.S129.todo) ++ Forest.Seg.S130.todo) ++ Forest.Seg.S131.todo) ++ Forest.Seg.S132.todo) ++ Forest.Seg.S133.todo) ++ Forest.Seg.S134.todo) ++ Forest.Seg.S135.todo) ++ Forest.Seg.S136.todo) ++ Forest.Seg.S137.todo) ++ Forest.Seg.S138.todo) ++ Forest.Seg.S139.todo) ++ Forest.Seg.S140.todo) ++ Forest.Seg.S141.todo) ++ Forest.Seg.S142.todo) ++ Forest.Seg.S143.todo)

theorem covered : Forest.Reduction keys rest :=
  (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append Forest.Seg.S128.local_ok Forest.Seg.S129.local_ok) Forest.Seg.S130.local_ok) Forest.Seg.S131.local_ok) Forest.Seg.S132.local_ok) Forest.Seg.S133.local_ok) Forest.Seg.S134.local_ok) Forest.Seg.S135.local_ok) Forest.Seg.S136.local_ok) Forest.Seg.S137.local_ok) Forest.Seg.S138.local_ok) Forest.Seg.S139.local_ok) Forest.Seg.S140.local_ok) Forest.Seg.S141.local_ok) Forest.Seg.S142.local_ok) Forest.Seg.S143.local_ok)

theorem completed : Done Whole.census rest :=
  (app (app (app (app (app (app (app (app (app (app (app (app (app (app (app Final.S128.completed Final.S129.completed) Final.S130.completed) Final.S131.completed) Final.S132.completed) Final.S133.completed) Final.S134.completed) Final.S135.completed) Final.S136.completed) Final.S137.completed) Final.S138.completed) Final.S139.completed) Final.S140.completed) Final.S141.completed) Final.S142.completed) Final.S143.completed)

theorem window : Window Generation.Layer18.dictionary 262144 294912 keys :=
  (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat Align.S128.window Align.S129.window) Align.S130.window) Align.S131.window) Align.S132.window) Align.S133.window) Align.S134.window) Align.S135.window) Align.S136.window) Align.S137.window) Align.S138.window) Align.S139.window) Align.S140.window) Align.S141.window) Align.S142.window) Align.S143.window)

#print axioms covered
#print axioms completed
#print axioms window
end Thomson18.Deletion.Images.Final.G08
