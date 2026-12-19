import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S072

/-! Forest segment 72 occupies addresses 147456 to 149503 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S072
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 147456 149504 Forest.Seg.S072.here :=
  interval Forest.Seg.S072.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S072
