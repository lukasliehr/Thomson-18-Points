import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S199

/-! Forest segment 199 occupies addresses 407552 to 409599 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S199
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 407552 409600 Forest.Seg.S199.here :=
  interval Forest.Seg.S199.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S199
