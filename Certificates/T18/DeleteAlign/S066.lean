import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S066

/-! Forest segment 66 occupies addresses 135168 to 137215 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S066
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 135168 137216 Forest.Seg.S066.here :=
  interval Forest.Seg.S066.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S066
