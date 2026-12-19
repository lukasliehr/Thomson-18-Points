import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S181

/-! Forest segment 181 occupies addresses 370688 to 372735 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S181
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 370688 372736 Forest.Seg.S181.here :=
  interval Forest.Seg.S181.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S181
