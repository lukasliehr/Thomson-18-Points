import T18.DeleteJoin
import T18.DeleteDone.S176
import T18.DeleteAlign.S176
import T18.DeleteDone.S177
import T18.DeleteAlign.S177
import T18.DeleteDone.S178
import T18.DeleteAlign.S178
import T18.DeleteDone.S179
import T18.DeleteAlign.S179
import T18.DeleteDone.S180
import T18.DeleteAlign.S180
import T18.DeleteDone.S181
import T18.DeleteAlign.S181
import T18.DeleteDone.S182
import T18.DeleteAlign.S182
import T18.DeleteDone.S183
import T18.DeleteAlign.S183
import T18.DeleteDone.S184
import T18.DeleteAlign.S184
import T18.DeleteDone.S185
import T18.DeleteAlign.S185
import T18.DeleteDone.S186
import T18.DeleteAlign.S186
import T18.DeleteDone.S187
import T18.DeleteAlign.S187
import T18.DeleteDone.S188
import T18.DeleteAlign.S188
import T18.DeleteDone.S189
import T18.DeleteAlign.S189
import T18.DeleteDone.S190
import T18.DeleteAlign.S190
import T18.DeleteDone.S191
import T18.DeleteAlign.S191

/-! Forest segments 176 to 191 together. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.G11
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Graph :=
  (((((((((((((((Forest.Seg.S176.here ++ Forest.Seg.S177.here) ++ Forest.Seg.S178.here) ++ Forest.Seg.S179.here) ++ Forest.Seg.S180.here) ++ Forest.Seg.S181.here) ++ Forest.Seg.S182.here) ++ Forest.Seg.S183.here) ++ Forest.Seg.S184.here) ++ Forest.Seg.S185.here) ++ Forest.Seg.S186.here) ++ Forest.Seg.S187.here) ++ Forest.Seg.S188.here) ++ Forest.Seg.S189.here) ++ Forest.Seg.S190.here) ++ Forest.Seg.S191.here)
def rest : List Graph :=
  (((((((((((((((Forest.Seg.S176.todo ++ Forest.Seg.S177.todo) ++ Forest.Seg.S178.todo) ++ Forest.Seg.S179.todo) ++ Forest.Seg.S180.todo) ++ Forest.Seg.S181.todo) ++ Forest.Seg.S182.todo) ++ Forest.Seg.S183.todo) ++ Forest.Seg.S184.todo) ++ Forest.Seg.S185.todo) ++ Forest.Seg.S186.todo) ++ Forest.Seg.S187.todo) ++ Forest.Seg.S188.todo) ++ Forest.Seg.S189.todo) ++ Forest.Seg.S190.todo) ++ Forest.Seg.S191.todo)

theorem covered : Forest.Reduction keys rest :=
  (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append Forest.Seg.S176.local_ok Forest.Seg.S177.local_ok) Forest.Seg.S178.local_ok) Forest.Seg.S179.local_ok) Forest.Seg.S180.local_ok) Forest.Seg.S181.local_ok) Forest.Seg.S182.local_ok) Forest.Seg.S183.local_ok) Forest.Seg.S184.local_ok) Forest.Seg.S185.local_ok) Forest.Seg.S186.local_ok) Forest.Seg.S187.local_ok) Forest.Seg.S188.local_ok) Forest.Seg.S189.local_ok) Forest.Seg.S190.local_ok) Forest.Seg.S191.local_ok)

theorem completed : Done Whole.census rest :=
  (app (app (app (app (app (app (app (app (app (app (app (app (app (app (app Final.S176.completed Final.S177.completed) Final.S178.completed) Final.S179.completed) Final.S180.completed) Final.S181.completed) Final.S182.completed) Final.S183.completed) Final.S184.completed) Final.S185.completed) Final.S186.completed) Final.S187.completed) Final.S188.completed) Final.S189.completed) Final.S190.completed) Final.S191.completed)

theorem window : Window Generation.Layer18.dictionary 360448 393216 keys :=
  (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat Align.S176.window Align.S177.window) Align.S178.window) Align.S179.window) Align.S180.window) Align.S181.window) Align.S182.window) Align.S183.window) Align.S184.window) Align.S185.window) Align.S186.window) Align.S187.window) Align.S188.window) Align.S189.window) Align.S190.window) Align.S191.window)

#print axioms covered
#print axioms completed
#print axioms window
end Thomson18.Deletion.Images.Final.G11
