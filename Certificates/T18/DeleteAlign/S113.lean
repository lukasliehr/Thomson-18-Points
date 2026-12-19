import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S113

/-! Forest segment 113 occupies addresses 231424 to 233471 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S113
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 231424 233472 Forest.Seg.S113.here :=
  interval Forest.Seg.S113.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S113
