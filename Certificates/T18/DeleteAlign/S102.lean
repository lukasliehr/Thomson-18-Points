import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S102

/-! Forest segment 102 occupies addresses 208896 to 210943 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S102
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 208896 210944 Forest.Seg.S102.here :=
  interval Forest.Seg.S102.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S102
