import T18.DeleteJoin
import T18.DeleteDone.S144
import T18.DeleteAlign.S144
import T18.DeleteDone.S145
import T18.DeleteAlign.S145
import T18.DeleteDone.S146
import T18.DeleteAlign.S146
import T18.DeleteDone.S147
import T18.DeleteAlign.S147
import T18.DeleteDone.S148
import T18.DeleteAlign.S148
import T18.DeleteDone.S149
import T18.DeleteAlign.S149
import T18.DeleteDone.S150
import T18.DeleteAlign.S150
import T18.DeleteDone.S151
import T18.DeleteAlign.S151
import T18.DeleteDone.S152
import T18.DeleteAlign.S152
import T18.DeleteDone.S153
import T18.DeleteAlign.S153
import T18.DeleteDone.S154
import T18.DeleteAlign.S154
import T18.DeleteDone.S155
import T18.DeleteAlign.S155
import T18.DeleteDone.S156
import T18.DeleteAlign.S156
import T18.DeleteDone.S157
import T18.DeleteAlign.S157
import T18.DeleteDone.S158
import T18.DeleteAlign.S158
import T18.DeleteDone.S159
import T18.DeleteAlign.S159

/-! Forest segments 144 to 159 together. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.G09
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Graph :=
  (((((((((((((((Forest.Seg.S144.here ++ Forest.Seg.S145.here) ++ Forest.Seg.S146.here) ++ Forest.Seg.S147.here) ++ Forest.Seg.S148.here) ++ Forest.Seg.S149.here) ++ Forest.Seg.S150.here) ++ Forest.Seg.S151.here) ++ Forest.Seg.S152.here) ++ Forest.Seg.S153.here) ++ Forest.Seg.S154.here) ++ Forest.Seg.S155.here) ++ Forest.Seg.S156.here) ++ Forest.Seg.S157.here) ++ Forest.Seg.S158.here) ++ Forest.Seg.S159.here)
def rest : List Graph :=
  (((((((((((((((Forest.Seg.S144.todo ++ Forest.Seg.S145.todo) ++ Forest.Seg.S146.todo) ++ Forest.Seg.S147.todo) ++ Forest.Seg.S148.todo) ++ Forest.Seg.S149.todo) ++ Forest.Seg.S150.todo) ++ Forest.Seg.S151.todo) ++ Forest.Seg.S152.todo) ++ Forest.Seg.S153.todo) ++ Forest.Seg.S154.todo) ++ Forest.Seg.S155.todo) ++ Forest.Seg.S156.todo) ++ Forest.Seg.S157.todo) ++ Forest.Seg.S158.todo) ++ Forest.Seg.S159.todo)

theorem covered : Forest.Reduction keys rest :=
  (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append Forest.Seg.S144.local_ok Forest.Seg.S145.local_ok) Forest.Seg.S146.local_ok) Forest.Seg.S147.local_ok) Forest.Seg.S148.local_ok) Forest.Seg.S149.local_ok) Forest.Seg.S150.local_ok) Forest.Seg.S151.local_ok) Forest.Seg.S152.local_ok) Forest.Seg.S153.local_ok) Forest.Seg.S154.local_ok) Forest.Seg.S155.local_ok) Forest.Seg.S156.local_ok) Forest.Seg.S157.local_ok) Forest.Seg.S158.local_ok) Forest.Seg.S159.local_ok)

theorem completed : Done Whole.census rest :=
  (app (app (app (app (app (app (app (app (app (app (app (app (app (app (app Final.S144.completed Final.S145.completed) Final.S146.completed) Final.S147.completed) Final.S148.completed) Final.S149.completed) Final.S150.completed) Final.S151.completed) Final.S152.completed) Final.S153.completed) Final.S154.completed) Final.S155.completed) Final.S156.completed) Final.S157.completed) Final.S158.completed) Final.S159.completed)

theorem window : Window Generation.Layer18.dictionary 294912 327680 keys :=
  (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat Align.S144.window Align.S145.window) Align.S146.window) Align.S147.window) Align.S148.window) Align.S149.window) Align.S150.window) Align.S151.window) Align.S152.window) Align.S153.window) Align.S154.window) Align.S155.window) Align.S156.window) Align.S157.window) Align.S158.window) Align.S159.window)

#print axioms covered
#print axioms completed
#print axioms window
end Thomson18.Deletion.Images.Final.G09
