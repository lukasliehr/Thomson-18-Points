import T18.DeleteJoin
import T18.DeleteDone.S016
import T18.DeleteAlign.S016
import T18.DeleteDone.S017
import T18.DeleteAlign.S017
import T18.DeleteDone.S018
import T18.DeleteAlign.S018
import T18.DeleteDone.S019
import T18.DeleteAlign.S019
import T18.DeleteDone.S020
import T18.DeleteAlign.S020
import T18.DeleteDone.S021
import T18.DeleteAlign.S021
import T18.DeleteDone.S022
import T18.DeleteAlign.S022
import T18.DeleteDone.S023
import T18.DeleteAlign.S023
import T18.DeleteDone.S024
import T18.DeleteAlign.S024
import T18.DeleteDone.S025
import T18.DeleteAlign.S025
import T18.DeleteDone.S026
import T18.DeleteAlign.S026
import T18.DeleteDone.S027
import T18.DeleteAlign.S027
import T18.DeleteDone.S028
import T18.DeleteAlign.S028
import T18.DeleteDone.S029
import T18.DeleteAlign.S029
import T18.DeleteDone.S030
import T18.DeleteAlign.S030
import T18.DeleteDone.S031
import T18.DeleteAlign.S031

/-! Forest segments 16 to 31 together. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.G01
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Graph :=
  (((((((((((((((Forest.Seg.S016.here ++ Forest.Seg.S017.here) ++ Forest.Seg.S018.here) ++ Forest.Seg.S019.here) ++ Forest.Seg.S020.here) ++ Forest.Seg.S021.here) ++ Forest.Seg.S022.here) ++ Forest.Seg.S023.here) ++ Forest.Seg.S024.here) ++ Forest.Seg.S025.here) ++ Forest.Seg.S026.here) ++ Forest.Seg.S027.here) ++ Forest.Seg.S028.here) ++ Forest.Seg.S029.here) ++ Forest.Seg.S030.here) ++ Forest.Seg.S031.here)
def rest : List Graph :=
  (((((((((((((((Forest.Seg.S016.todo ++ Forest.Seg.S017.todo) ++ Forest.Seg.S018.todo) ++ Forest.Seg.S019.todo) ++ Forest.Seg.S020.todo) ++ Forest.Seg.S021.todo) ++ Forest.Seg.S022.todo) ++ Forest.Seg.S023.todo) ++ Forest.Seg.S024.todo) ++ Forest.Seg.S025.todo) ++ Forest.Seg.S026.todo) ++ Forest.Seg.S027.todo) ++ Forest.Seg.S028.todo) ++ Forest.Seg.S029.todo) ++ Forest.Seg.S030.todo) ++ Forest.Seg.S031.todo)

theorem covered : Forest.Reduction keys rest :=
  (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append Forest.Seg.S016.local_ok Forest.Seg.S017.local_ok) Forest.Seg.S018.local_ok) Forest.Seg.S019.local_ok) Forest.Seg.S020.local_ok) Forest.Seg.S021.local_ok) Forest.Seg.S022.local_ok) Forest.Seg.S023.local_ok) Forest.Seg.S024.local_ok) Forest.Seg.S025.local_ok) Forest.Seg.S026.local_ok) Forest.Seg.S027.local_ok) Forest.Seg.S028.local_ok) Forest.Seg.S029.local_ok) Forest.Seg.S030.local_ok) Forest.Seg.S031.local_ok)

theorem completed : Done Whole.census rest :=
  (app (app (app (app (app (app (app (app (app (app (app (app (app (app (app Final.S016.completed Final.S017.completed) Final.S018.completed) Final.S019.completed) Final.S020.completed) Final.S021.completed) Final.S022.completed) Final.S023.completed) Final.S024.completed) Final.S025.completed) Final.S026.completed) Final.S027.completed) Final.S028.completed) Final.S029.completed) Final.S030.completed) Final.S031.completed)

theorem window : Window Generation.Layer18.dictionary 32768 65536 keys :=
  (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat Align.S016.window Align.S017.window) Align.S018.window) Align.S019.window) Align.S020.window) Align.S021.window) Align.S022.window) Align.S023.window) Align.S024.window) Align.S025.window) Align.S026.window) Align.S027.window) Align.S028.window) Align.S029.window) Align.S030.window) Align.S031.window)

#print axioms covered
#print axioms completed
#print axioms window
end Thomson18.Deletion.Images.Final.G01
