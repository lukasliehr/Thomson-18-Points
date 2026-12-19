import T18.DeleteJoin
import T18.DeleteDone.S112
import T18.DeleteAlign.S112
import T18.DeleteDone.S113
import T18.DeleteAlign.S113
import T18.DeleteDone.S114
import T18.DeleteAlign.S114
import T18.DeleteDone.S115
import T18.DeleteAlign.S115
import T18.DeleteDone.S116
import T18.DeleteAlign.S116
import T18.DeleteDone.S117
import T18.DeleteAlign.S117
import T18.DeleteDone.S118
import T18.DeleteAlign.S118
import T18.DeleteDone.S119
import T18.DeleteAlign.S119
import T18.DeleteDone.S120
import T18.DeleteAlign.S120
import T18.DeleteDone.S121
import T18.DeleteAlign.S121
import T18.DeleteDone.S122
import T18.DeleteAlign.S122
import T18.DeleteDone.S123
import T18.DeleteAlign.S123
import T18.DeleteDone.S124
import T18.DeleteAlign.S124
import T18.DeleteDone.S125
import T18.DeleteAlign.S125
import T18.DeleteDone.S126
import T18.DeleteAlign.S126
import T18.DeleteDone.S127
import T18.DeleteAlign.S127

/-! Forest segments 112 to 127 together. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.G07
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Graph :=
  (((((((((((((((Forest.Seg.S112.here ++ Forest.Seg.S113.here) ++ Forest.Seg.S114.here) ++ Forest.Seg.S115.here) ++ Forest.Seg.S116.here) ++ Forest.Seg.S117.here) ++ Forest.Seg.S118.here) ++ Forest.Seg.S119.here) ++ Forest.Seg.S120.here) ++ Forest.Seg.S121.here) ++ Forest.Seg.S122.here) ++ Forest.Seg.S123.here) ++ Forest.Seg.S124.here) ++ Forest.Seg.S125.here) ++ Forest.Seg.S126.here) ++ Forest.Seg.S127.here)
def rest : List Graph :=
  (((((((((((((((Forest.Seg.S112.todo ++ Forest.Seg.S113.todo) ++ Forest.Seg.S114.todo) ++ Forest.Seg.S115.todo) ++ Forest.Seg.S116.todo) ++ Forest.Seg.S117.todo) ++ Forest.Seg.S118.todo) ++ Forest.Seg.S119.todo) ++ Forest.Seg.S120.todo) ++ Forest.Seg.S121.todo) ++ Forest.Seg.S122.todo) ++ Forest.Seg.S123.todo) ++ Forest.Seg.S124.todo) ++ Forest.Seg.S125.todo) ++ Forest.Seg.S126.todo) ++ Forest.Seg.S127.todo)

theorem covered : Forest.Reduction keys rest :=
  (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append Forest.Seg.S112.local_ok Forest.Seg.S113.local_ok) Forest.Seg.S114.local_ok) Forest.Seg.S115.local_ok) Forest.Seg.S116.local_ok) Forest.Seg.S117.local_ok) Forest.Seg.S118.local_ok) Forest.Seg.S119.local_ok) Forest.Seg.S120.local_ok) Forest.Seg.S121.local_ok) Forest.Seg.S122.local_ok) Forest.Seg.S123.local_ok) Forest.Seg.S124.local_ok) Forest.Seg.S125.local_ok) Forest.Seg.S126.local_ok) Forest.Seg.S127.local_ok)

theorem completed : Done Whole.census rest :=
  (app (app (app (app (app (app (app (app (app (app (app (app (app (app (app Final.S112.completed Final.S113.completed) Final.S114.completed) Final.S115.completed) Final.S116.completed) Final.S117.completed) Final.S118.completed) Final.S119.completed) Final.S120.completed) Final.S121.completed) Final.S122.completed) Final.S123.completed) Final.S124.completed) Final.S125.completed) Final.S126.completed) Final.S127.completed)

theorem window : Window Generation.Layer18.dictionary 229376 262144 keys :=
  (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat Align.S112.window Align.S113.window) Align.S114.window) Align.S115.window) Align.S116.window) Align.S117.window) Align.S118.window) Align.S119.window) Align.S120.window) Align.S121.window) Align.S122.window) Align.S123.window) Align.S124.window) Align.S125.window) Align.S126.window) Align.S127.window)

#print axioms covered
#print axioms completed
#print axioms window
end Thomson18.Deletion.Images.Final.G07
