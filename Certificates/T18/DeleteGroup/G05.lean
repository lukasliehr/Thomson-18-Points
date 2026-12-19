import T18.DeleteJoin
import T18.DeleteDone.S080
import T18.DeleteAlign.S080
import T18.DeleteDone.S081
import T18.DeleteAlign.S081
import T18.DeleteDone.S082
import T18.DeleteAlign.S082
import T18.DeleteDone.S083
import T18.DeleteAlign.S083
import T18.DeleteDone.S084
import T18.DeleteAlign.S084
import T18.DeleteDone.S085
import T18.DeleteAlign.S085
import T18.DeleteDone.S086
import T18.DeleteAlign.S086
import T18.DeleteDone.S087
import T18.DeleteAlign.S087
import T18.DeleteDone.S088
import T18.DeleteAlign.S088
import T18.DeleteDone.S089
import T18.DeleteAlign.S089
import T18.DeleteDone.S090
import T18.DeleteAlign.S090
import T18.DeleteDone.S091
import T18.DeleteAlign.S091
import T18.DeleteDone.S092
import T18.DeleteAlign.S092
import T18.DeleteDone.S093
import T18.DeleteAlign.S093
import T18.DeleteDone.S094
import T18.DeleteAlign.S094
import T18.DeleteDone.S095
import T18.DeleteAlign.S095

/-! Forest segments 80 to 95 together. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.G05
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Graph :=
  (((((((((((((((Forest.Seg.S080.here ++ Forest.Seg.S081.here) ++ Forest.Seg.S082.here) ++ Forest.Seg.S083.here) ++ Forest.Seg.S084.here) ++ Forest.Seg.S085.here) ++ Forest.Seg.S086.here) ++ Forest.Seg.S087.here) ++ Forest.Seg.S088.here) ++ Forest.Seg.S089.here) ++ Forest.Seg.S090.here) ++ Forest.Seg.S091.here) ++ Forest.Seg.S092.here) ++ Forest.Seg.S093.here) ++ Forest.Seg.S094.here) ++ Forest.Seg.S095.here)
def rest : List Graph :=
  (((((((((((((((Forest.Seg.S080.todo ++ Forest.Seg.S081.todo) ++ Forest.Seg.S082.todo) ++ Forest.Seg.S083.todo) ++ Forest.Seg.S084.todo) ++ Forest.Seg.S085.todo) ++ Forest.Seg.S086.todo) ++ Forest.Seg.S087.todo) ++ Forest.Seg.S088.todo) ++ Forest.Seg.S089.todo) ++ Forest.Seg.S090.todo) ++ Forest.Seg.S091.todo) ++ Forest.Seg.S092.todo) ++ Forest.Seg.S093.todo) ++ Forest.Seg.S094.todo) ++ Forest.Seg.S095.todo)

theorem covered : Forest.Reduction keys rest :=
  (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append Forest.Seg.S080.local_ok Forest.Seg.S081.local_ok) Forest.Seg.S082.local_ok) Forest.Seg.S083.local_ok) Forest.Seg.S084.local_ok) Forest.Seg.S085.local_ok) Forest.Seg.S086.local_ok) Forest.Seg.S087.local_ok) Forest.Seg.S088.local_ok) Forest.Seg.S089.local_ok) Forest.Seg.S090.local_ok) Forest.Seg.S091.local_ok) Forest.Seg.S092.local_ok) Forest.Seg.S093.local_ok) Forest.Seg.S094.local_ok) Forest.Seg.S095.local_ok)

theorem completed : Done Whole.census rest :=
  (app (app (app (app (app (app (app (app (app (app (app (app (app (app (app Final.S080.completed Final.S081.completed) Final.S082.completed) Final.S083.completed) Final.S084.completed) Final.S085.completed) Final.S086.completed) Final.S087.completed) Final.S088.completed) Final.S089.completed) Final.S090.completed) Final.S091.completed) Final.S092.completed) Final.S093.completed) Final.S094.completed) Final.S095.completed)

theorem window : Window Generation.Layer18.dictionary 163840 196608 keys :=
  (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat Align.S080.window Align.S081.window) Align.S082.window) Align.S083.window) Align.S084.window) Align.S085.window) Align.S086.window) Align.S087.window) Align.S088.window) Align.S089.window) Align.S090.window) Align.S091.window) Align.S092.window) Align.S093.window) Align.S094.window) Align.S095.window)

#print axioms covered
#print axioms completed
#print axioms window
end Thomson18.Deletion.Images.Final.G05
