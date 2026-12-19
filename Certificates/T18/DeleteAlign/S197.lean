import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S197

/-! Forest segment 197 occupies addresses 403456 to 405503 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S197
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 403456 405504 Forest.Seg.S197.here :=
  interval Forest.Seg.S197.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S197
