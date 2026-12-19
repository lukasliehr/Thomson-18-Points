import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S135

/-! Forest segment 135 occupies addresses 276480 to 278527 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S135
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 276480 278528 Forest.Seg.S135.here :=
  interval Forest.Seg.S135.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S135
