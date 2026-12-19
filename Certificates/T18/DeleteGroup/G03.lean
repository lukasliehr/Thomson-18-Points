import T18.DeleteJoin
import T18.DeleteDone.S048
import T18.DeleteAlign.S048
import T18.DeleteDone.S049
import T18.DeleteAlign.S049
import T18.DeleteDone.S050
import T18.DeleteAlign.S050
import T18.DeleteDone.S051
import T18.DeleteAlign.S051
import T18.DeleteDone.S052
import T18.DeleteAlign.S052
import T18.DeleteDone.S053
import T18.DeleteAlign.S053
import T18.DeleteDone.S054
import T18.DeleteAlign.S054
import T18.DeleteDone.S055
import T18.DeleteAlign.S055
import T18.DeleteDone.S056
import T18.DeleteAlign.S056
import T18.DeleteDone.S057
import T18.DeleteAlign.S057
import T18.DeleteDone.S058
import T18.DeleteAlign.S058
import T18.DeleteDone.S059
import T18.DeleteAlign.S059
import T18.DeleteDone.S060
import T18.DeleteAlign.S060
import T18.DeleteDone.S061
import T18.DeleteAlign.S061
import T18.DeleteDone.S062
import T18.DeleteAlign.S062
import T18.DeleteDone.S063
import T18.DeleteAlign.S063

/-! Forest segments 48 to 63 together. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.G03
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Graph :=
  (((((((((((((((Forest.Seg.S048.here ++ Forest.Seg.S049.here) ++ Forest.Seg.S050.here) ++ Forest.Seg.S051.here) ++ Forest.Seg.S052.here) ++ Forest.Seg.S053.here) ++ Forest.Seg.S054.here) ++ Forest.Seg.S055.here) ++ Forest.Seg.S056.here) ++ Forest.Seg.S057.here) ++ Forest.Seg.S058.here) ++ Forest.Seg.S059.here) ++ Forest.Seg.S060.here) ++ Forest.Seg.S061.here) ++ Forest.Seg.S062.here) ++ Forest.Seg.S063.here)
def rest : List Graph :=
  (((((((((((((((Forest.Seg.S048.todo ++ Forest.Seg.S049.todo) ++ Forest.Seg.S050.todo) ++ Forest.Seg.S051.todo) ++ Forest.Seg.S052.todo) ++ Forest.Seg.S053.todo) ++ Forest.Seg.S054.todo) ++ Forest.Seg.S055.todo) ++ Forest.Seg.S056.todo) ++ Forest.Seg.S057.todo) ++ Forest.Seg.S058.todo) ++ Forest.Seg.S059.todo) ++ Forest.Seg.S060.todo) ++ Forest.Seg.S061.todo) ++ Forest.Seg.S062.todo) ++ Forest.Seg.S063.todo)

theorem covered : Forest.Reduction keys rest :=
  (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append Forest.Seg.S048.local_ok Forest.Seg.S049.local_ok) Forest.Seg.S050.local_ok) Forest.Seg.S051.local_ok) Forest.Seg.S052.local_ok) Forest.Seg.S053.local_ok) Forest.Seg.S054.local_ok) Forest.Seg.S055.local_ok) Forest.Seg.S056.local_ok) Forest.Seg.S057.local_ok) Forest.Seg.S058.local_ok) Forest.Seg.S059.local_ok) Forest.Seg.S060.local_ok) Forest.Seg.S061.local_ok) Forest.Seg.S062.local_ok) Forest.Seg.S063.local_ok)

theorem completed : Done Whole.census rest :=
  (app (app (app (app (app (app (app (app (app (app (app (app (app (app (app Final.S048.completed Final.S049.completed) Final.S050.completed) Final.S051.completed) Final.S052.completed) Final.S053.completed) Final.S054.completed) Final.S055.completed) Final.S056.completed) Final.S057.completed) Final.S058.completed) Final.S059.completed) Final.S060.completed) Final.S061.completed) Final.S062.completed) Final.S063.completed)

theorem window : Window Generation.Layer18.dictionary 98304 131072 keys :=
  (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat Align.S048.window Align.S049.window) Align.S050.window) Align.S051.window) Align.S052.window) Align.S053.window) Align.S054.window) Align.S055.window) Align.S056.window) Align.S057.window) Align.S058.window) Align.S059.window) Align.S060.window) Align.S061.window) Align.S062.window) Align.S063.window)

#print axioms covered
#print axioms completed
#print axioms window
end Thomson18.Deletion.Images.Final.G03
