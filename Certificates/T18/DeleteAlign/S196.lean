import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S196

/-! Forest segment 196 occupies addresses 401408 to 403455 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S196
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 401408 403456 Forest.Seg.S196.here :=
  interval Forest.Seg.S196.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S196
