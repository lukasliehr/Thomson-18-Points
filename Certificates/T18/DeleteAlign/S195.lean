import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S195

/-! Forest segment 195 occupies addresses 399360 to 401407 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S195
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 399360 401408 Forest.Seg.S195.here :=
  interval Forest.Seg.S195.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S195
