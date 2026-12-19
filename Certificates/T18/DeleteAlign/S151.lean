import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S151

/-! Forest segment 151 occupies addresses 309248 to 311295 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S151
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 309248 311296 Forest.Seg.S151.here :=
  interval Forest.Seg.S151.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S151
