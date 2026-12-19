import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S180

/-! Forest segment 180 occupies addresses 368640 to 370687 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S180
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 368640 370688 Forest.Seg.S180.here :=
  interval Forest.Seg.S180.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S180
