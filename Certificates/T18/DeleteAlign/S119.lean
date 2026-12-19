import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S119

/-! Forest segment 119 occupies addresses 243712 to 245759 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S119
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 243712 245760 Forest.Seg.S119.here :=
  interval Forest.Seg.S119.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S119
