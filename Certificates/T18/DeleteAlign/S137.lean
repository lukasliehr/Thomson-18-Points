import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S137

/-! Forest segment 137 occupies addresses 280576 to 282623 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S137
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 280576 282624 Forest.Seg.S137.here :=
  interval Forest.Seg.S137.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S137
