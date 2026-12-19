import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S117

/-! Forest segment 117 occupies addresses 239616 to 241663 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S117
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 239616 241664 Forest.Seg.S117.here :=
  interval Forest.Seg.S117.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S117
