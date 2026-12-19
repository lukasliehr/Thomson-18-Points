import T18.DeleteJoin
import T18.DeleteDone.S160
import T18.DeleteAlign.S160
import T18.DeleteDone.S161
import T18.DeleteAlign.S161
import T18.DeleteDone.S162
import T18.DeleteAlign.S162
import T18.DeleteDone.S163
import T18.DeleteAlign.S163
import T18.DeleteDone.S164
import T18.DeleteAlign.S164
import T18.DeleteDone.S165
import T18.DeleteAlign.S165
import T18.DeleteDone.S166
import T18.DeleteAlign.S166
import T18.DeleteDone.S167
import T18.DeleteAlign.S167
import T18.DeleteDone.S168
import T18.DeleteAlign.S168
import T18.DeleteDone.S169
import T18.DeleteAlign.S169
import T18.DeleteDone.S170
import T18.DeleteAlign.S170
import T18.DeleteDone.S171
import T18.DeleteAlign.S171
import T18.DeleteDone.S172
import T18.DeleteAlign.S172
import T18.DeleteDone.S173
import T18.DeleteAlign.S173
import T18.DeleteDone.S174
import T18.DeleteAlign.S174
import T18.DeleteDone.S175
import T18.DeleteAlign.S175

/-! Forest segments 160 to 175 together. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.G10
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Graph :=
  (((((((((((((((Forest.Seg.S160.here ++ Forest.Seg.S161.here) ++ Forest.Seg.S162.here) ++ Forest.Seg.S163.here) ++ Forest.Seg.S164.here) ++ Forest.Seg.S165.here) ++ Forest.Seg.S166.here) ++ Forest.Seg.S167.here) ++ Forest.Seg.S168.here) ++ Forest.Seg.S169.here) ++ Forest.Seg.S170.here) ++ Forest.Seg.S171.here) ++ Forest.Seg.S172.here) ++ Forest.Seg.S173.here) ++ Forest.Seg.S174.here) ++ Forest.Seg.S175.here)
def rest : List Graph :=
  (((((((((((((((Forest.Seg.S160.todo ++ Forest.Seg.S161.todo) ++ Forest.Seg.S162.todo) ++ Forest.Seg.S163.todo) ++ Forest.Seg.S164.todo) ++ Forest.Seg.S165.todo) ++ Forest.Seg.S166.todo) ++ Forest.Seg.S167.todo) ++ Forest.Seg.S168.todo) ++ Forest.Seg.S169.todo) ++ Forest.Seg.S170.todo) ++ Forest.Seg.S171.todo) ++ Forest.Seg.S172.todo) ++ Forest.Seg.S173.todo) ++ Forest.Seg.S174.todo) ++ Forest.Seg.S175.todo)

theorem covered : Forest.Reduction keys rest :=
  (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append Forest.Seg.S160.local_ok Forest.Seg.S161.local_ok) Forest.Seg.S162.local_ok) Forest.Seg.S163.local_ok) Forest.Seg.S164.local_ok) Forest.Seg.S165.local_ok) Forest.Seg.S166.local_ok) Forest.Seg.S167.local_ok) Forest.Seg.S168.local_ok) Forest.Seg.S169.local_ok) Forest.Seg.S170.local_ok) Forest.Seg.S171.local_ok) Forest.Seg.S172.local_ok) Forest.Seg.S173.local_ok) Forest.Seg.S174.local_ok) Forest.Seg.S175.local_ok)

theorem completed : Done Whole.census rest :=
  (app (app (app (app (app (app (app (app (app (app (app (app (app (app (app Final.S160.completed Final.S161.completed) Final.S162.completed) Final.S163.completed) Final.S164.completed) Final.S165.completed) Final.S166.completed) Final.S167.completed) Final.S168.completed) Final.S169.completed) Final.S170.completed) Final.S171.completed) Final.S172.completed) Final.S173.completed) Final.S174.completed) Final.S175.completed)

theorem window : Window Generation.Layer18.dictionary 327680 360448 keys :=
  (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat Align.S160.window Align.S161.window) Align.S162.window) Align.S163.window) Align.S164.window) Align.S165.window) Align.S166.window) Align.S167.window) Align.S168.window) Align.S169.window) Align.S170.window) Align.S171.window) Align.S172.window) Align.S173.window) Align.S174.window) Align.S175.window)

#print axioms covered
#print axioms completed
#print axioms window
end Thomson18.Deletion.Images.Final.G10
