import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S150

/-! Forest segment 150 occupies addresses 307200 to 309247 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S150
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 307200 309248 Forest.Seg.S150.here :=
  interval Forest.Seg.S150.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S150
