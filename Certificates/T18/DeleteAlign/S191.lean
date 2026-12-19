import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S191

/-! Forest segment 191 occupies addresses 391168 to 393215 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S191
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 391168 393216 Forest.Seg.S191.here :=
  interval Forest.Seg.S191.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S191
