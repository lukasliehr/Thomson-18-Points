import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S052

/-! Forest segment 52 occupies addresses 106496 to 108543 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S052
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 106496 108544 Forest.Seg.S052.here :=
  interval Forest.Seg.S052.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S052
