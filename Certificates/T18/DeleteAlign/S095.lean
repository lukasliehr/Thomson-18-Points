import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S095

/-! Forest segment 95 occupies addresses 194560 to 196607 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S095
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 194560 196608 Forest.Seg.S095.here :=
  interval Forest.Seg.S095.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S095
