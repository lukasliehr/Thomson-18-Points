import T18.DeleteJoin
import T18.DeleteDone.S000
import T18.DeleteAlign.S000
import T18.DeleteDone.S001
import T18.DeleteAlign.S001
import T18.DeleteDone.S002
import T18.DeleteAlign.S002
import T18.DeleteDone.S003
import T18.DeleteAlign.S003
import T18.DeleteDone.S004
import T18.DeleteAlign.S004
import T18.DeleteDone.S005
import T18.DeleteAlign.S005
import T18.DeleteDone.S006
import T18.DeleteAlign.S006
import T18.DeleteDone.S007
import T18.DeleteAlign.S007
import T18.DeleteDone.S008
import T18.DeleteAlign.S008
import T18.DeleteDone.S009
import T18.DeleteAlign.S009
import T18.DeleteDone.S010
import T18.DeleteAlign.S010
import T18.DeleteDone.S011
import T18.DeleteAlign.S011
import T18.DeleteDone.S012
import T18.DeleteAlign.S012
import T18.DeleteDone.S013
import T18.DeleteAlign.S013
import T18.DeleteDone.S014
import T18.DeleteAlign.S014
import T18.DeleteDone.S015
import T18.DeleteAlign.S015

/-! Forest segments 0 to 15 together. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.G00
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Graph :=
  (((((((((((((((Forest.Seg.S000.here ++ Forest.Seg.S001.here) ++ Forest.Seg.S002.here) ++ Forest.Seg.S003.here) ++ Forest.Seg.S004.here) ++ Forest.Seg.S005.here) ++ Forest.Seg.S006.here) ++ Forest.Seg.S007.here) ++ Forest.Seg.S008.here) ++ Forest.Seg.S009.here) ++ Forest.Seg.S010.here) ++ Forest.Seg.S011.here) ++ Forest.Seg.S012.here) ++ Forest.Seg.S013.here) ++ Forest.Seg.S014.here) ++ Forest.Seg.S015.here)
def rest : List Graph :=
  (((((((((((((((Forest.Seg.S000.todo ++ Forest.Seg.S001.todo) ++ Forest.Seg.S002.todo) ++ Forest.Seg.S003.todo) ++ Forest.Seg.S004.todo) ++ Forest.Seg.S005.todo) ++ Forest.Seg.S006.todo) ++ Forest.Seg.S007.todo) ++ Forest.Seg.S008.todo) ++ Forest.Seg.S009.todo) ++ Forest.Seg.S010.todo) ++ Forest.Seg.S011.todo) ++ Forest.Seg.S012.todo) ++ Forest.Seg.S013.todo) ++ Forest.Seg.S014.todo) ++ Forest.Seg.S015.todo)

theorem covered : Forest.Reduction keys rest :=
  (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append (Forest.Reduction.append Forest.Seg.S000.local_ok Forest.Seg.S001.local_ok) Forest.Seg.S002.local_ok) Forest.Seg.S003.local_ok) Forest.Seg.S004.local_ok) Forest.Seg.S005.local_ok) Forest.Seg.S006.local_ok) Forest.Seg.S007.local_ok) Forest.Seg.S008.local_ok) Forest.Seg.S009.local_ok) Forest.Seg.S010.local_ok) Forest.Seg.S011.local_ok) Forest.Seg.S012.local_ok) Forest.Seg.S013.local_ok) Forest.Seg.S014.local_ok) Forest.Seg.S015.local_ok)

theorem completed : Done Whole.census rest :=
  (app (app (app (app (app (app (app (app (app (app (app (app (app (app (app Final.S000.completed Final.S001.completed) Final.S002.completed) Final.S003.completed) Final.S004.completed) Final.S005.completed) Final.S006.completed) Final.S007.completed) Final.S008.completed) Final.S009.completed) Final.S010.completed) Final.S011.completed) Final.S012.completed) Final.S013.completed) Final.S014.completed) Final.S015.completed)

theorem window : Window Generation.Layer18.dictionary 0 32768 keys :=
  (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat (Window.concat Align.S000.window Align.S001.window) Align.S002.window) Align.S003.window) Align.S004.window) Align.S005.window) Align.S006.window) Align.S007.window) Align.S008.window) Align.S009.window) Align.S010.window) Align.S011.window) Align.S012.window) Align.S013.window) Align.S014.window) Align.S015.window)

#print axioms covered
#print axioms completed
#print axioms window
end Thomson18.Deletion.Images.Final.G00
