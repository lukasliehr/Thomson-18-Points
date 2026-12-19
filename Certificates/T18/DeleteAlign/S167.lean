import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S167

/-! Forest segment 167 occupies addresses 342016 to 344063 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S167
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 342016 344064 Forest.Seg.S167.here :=
  interval Forest.Seg.S167.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S167
