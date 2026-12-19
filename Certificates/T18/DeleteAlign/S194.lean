import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S194

/-! Forest segment 194 occupies addresses 397312 to 399359 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S194
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 397312 399360 Forest.Seg.S194.here :=
  interval Forest.Seg.S194.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S194
