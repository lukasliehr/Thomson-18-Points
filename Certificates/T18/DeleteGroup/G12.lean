import T18.DeleteJoin
import T18.DeleteDone.S192
import T18.DeleteAlign.S192
import T18.DeleteDone.S193
import T18.DeleteAlign.S193
import T18.DeleteDone.S194
import T18.DeleteAlign.S194
import T18.DeleteDone.S195
import T18.DeleteAlign.S195
import T18.DeleteDone.S196
import T18.DeleteAlign.S196
import T18.DeleteDone.S197
import T18.DeleteAlign.S197
import T18.DeleteDone.S198
import T18.DeleteAlign.S198
import T18.DeleteDone.S199
import T18.DeleteAlign.S199
import T18.DeleteDone.S200
import T18.DeleteAlign.S200
import T18.DeleteDone.S201
import T18.DeleteAlign.S201
import T18.DeleteDone.S202
import T18.DeleteAlign.S202
import T18.DeleteDone.S203
import T18.DeleteAlign.S203
import T18.DeleteDone.S204
import T18.DeleteAlign.S204
import T18.DeleteDone.S205
import T18.DeleteAlign.S205

/-! Forest segments 192 to 205 together. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.G12
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Graph :=
  (((((((((((((Forest.Seg.S192.here ++ Forest.Seg.S193.here) ++ Forest.Seg.S194.here) ++ Forest.Seg.S195.here) ++ Forest.Seg.S196.here) ++ Forest.Seg.S197.here) ++ Forest.Seg.S198.here) ++ Forest.Seg.S199.here) ++ Forest.Seg.S200.here) ++ Forest.Seg.S201.here) ++ Forest.Seg.S202.here) ++ Forest.Seg.S203.here) ++ Forest.Seg.S204.here) ++ Forest.Seg.S205.here)
def rest : List Graph :=
  (((((((((((((Forest.Seg.S192.todo ++ Forest.Seg.S193.todo) ++ Forest.Seg.S194.todo) ++ Forest.Seg.S195.todo) ++ Forest.Seg.S196.todo) ++ Forest.Seg.S197.todo) ++ Forest.Seg.S198.todo) ++ Forest.Seg.S199.todo) ++ Forest.Seg.S200.todo) ++ Forest.Seg.S201.todo) ++ Forest.Seg.S202.todo) ++ Forest.Seg.S203.todo) ++ Forest.Seg.S204.todo) ++ Forest.Seg.S205.todo)

theorem covered : Forest.Reduction keys rest :=
  (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append Forest.Seg.S192.local_ok Forest.Seg.S193.local_ok) Forest.Seg.S194.local_ok) Forest.Seg.S195.local_ok) Forest.Seg.S196.local_ok) Forest.Seg.S197.local_ok) Forest.Seg.S198.local_ok) Forest.Seg.S199.local_ok) Forest.Seg.S200.local_ok) Forest.Seg.S201.local_ok) Forest.Seg.S202.local_ok) Forest.Seg.S203.local_ok) Forest.Seg.S204.local_ok) Forest.Seg.S205.local_ok)

theorem completed : Done Whole.census rest :=
  (app (app (app (app (app (app (app (app (app (app (app (app (app Final.S192.completed Final.S193.completed) Final.S194.completed) Final.S195.completed) Final.S196.completed) Final.S197.completed) Final.S198.completed) Final.S199.completed) Final.S200.completed) Final.S201.completed) Final.S202.completed) Final.S203.completed) Final.S204.completed) Final.S205.completed)

theorem window : Window Generation.Layer18.dictionary 393216 421568 keys :=
  (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat Align.S192.window Align.S193.window) Align.S194.window) Align.S195.window) Align.S196.window) Align.S197.window) Align.S198.window) Align.S199.window) Align.S200.window) Align.S201.window) Align.S202.window) Align.S203.window) Align.S204.window) Align.S205.window)

#print axioms covered
#print axioms completed
#print axioms window
end Thomson18.Deletion.Images.Final.G12
