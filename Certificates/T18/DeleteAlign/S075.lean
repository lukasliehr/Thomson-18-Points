import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S075

/-! Forest segment 75 occupies addresses 153600 to 155647 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S075
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 153600 155648 Forest.Seg.S075.here :=
  interval Forest.Seg.S075.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S075
