import T18.DeleteJoin
import T18.DeleteDone.S096
import T18.DeleteAlign.S096
import T18.DeleteDone.S097
import T18.DeleteAlign.S097
import T18.DeleteDone.S098
import T18.DeleteAlign.S098
import T18.DeleteDone.S099
import T18.DeleteAlign.S099
import T18.DeleteDone.S100
import T18.DeleteAlign.S100
import T18.DeleteDone.S101
import T18.DeleteAlign.S101
import T18.DeleteDone.S102
import T18.DeleteAlign.S102
import T18.DeleteDone.S103
import T18.DeleteAlign.S103
import T18.DeleteDone.S104
import T18.DeleteAlign.S104
import T18.DeleteDone.S105
import T18.DeleteAlign.S105
import T18.DeleteDone.S106
import T18.DeleteAlign.S106
import T18.DeleteDone.S107
import T18.DeleteAlign.S107
import T18.DeleteDone.S108
import T18.DeleteAlign.S108
import T18.DeleteDone.S109
import T18.DeleteAlign.S109
import T18.DeleteDone.S110
import T18.DeleteAlign.S110
import T18.DeleteDone.S111
import T18.DeleteAlign.S111

/-! Forest segments 96 to 111 together. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.G06
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Graph :=
  (((((((((((((((Forest.Seg.S096.here ++ Forest.Seg.S097.here) ++ Forest.Seg.S098.here) ++ Forest.Seg.S099.here) ++ Forest.Seg.S100.here) ++ Forest.Seg.S101.here) ++ Forest.Seg.S102.here) ++ Forest.Seg.S103.here) ++ Forest.Seg.S104.here) ++ Forest.Seg.S105.here) ++ Forest.Seg.S106.here) ++ Forest.Seg.S107.here) ++ Forest.Seg.S108.here) ++ Forest.Seg.S109.here) ++ Forest.Seg.S110.here) ++ Forest.Seg.S111.here)
def rest : List Graph :=
  (((((((((((((((Forest.Seg.S096.todo ++ Forest.Seg.S097.todo) ++ Forest.Seg.S098.todo) ++ Forest.Seg.S099.todo) ++ Forest.Seg.S100.todo) ++ Forest.Seg.S101.todo) ++ Forest.Seg.S102.todo) ++ Forest.Seg.S103.todo) ++ Forest.Seg.S104.todo) ++ Forest.Seg.S105.todo) ++ Forest.Seg.S106.todo) ++ Forest.Seg.S107.todo) ++ Forest.Seg.S108.todo) ++ Forest.Seg.S109.todo) ++ Forest.Seg.S110.todo) ++ Forest.Seg.S111.todo)

theorem covered : Forest.Reduction keys rest :=
  (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append Forest.Seg.S096.local_ok Forest.Seg.S097.local_ok) Forest.Seg.S098.local_ok) Forest.Seg.S099.local_ok) Forest.Seg.S100.local_ok) Forest.Seg.S101.local_ok) Forest.Seg.S102.local_ok) Forest.Seg.S103.local_ok) Forest.Seg.S104.local_ok) Forest.Seg.S105.local_ok) Forest.Seg.S106.local_ok) Forest.Seg.S107.local_ok) Forest.Seg.S108.local_ok) Forest.Seg.S109.local_ok) Forest.Seg.S110.local_ok) Forest.Seg.S111.local_ok)

theorem completed : Done Whole.census rest :=
  (app (app (app (app (app (app (app (app (app (app (app (app (app (app (app Final.S096.completed Final.S097.completed) Final.S098.completed) Final.S099.completed) Final.S100.completed) Final.S101.completed) Final.S102.completed) Final.S103.completed) Final.S104.completed) Final.S105.completed) Final.S106.completed) Final.S107.completed) Final.S108.completed) Final.S109.completed) Final.S110.completed) Final.S111.completed)

theorem window : Window Generation.Layer18.dictionary 196608 229376 keys :=
  (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat Align.S096.window Align.S097.window) Align.S098.window) Align.S099.window) Align.S100.window) Align.S101.window) Align.S102.window) Align.S103.window) Align.S104.window) Align.S105.window) Align.S106.window) Align.S107.window) Align.S108.window) Align.S109.window) Align.S110.window) Align.S111.window)

#print axioms covered
#print axioms completed
#print axioms window
end Thomson18.Deletion.Images.Final.G06
