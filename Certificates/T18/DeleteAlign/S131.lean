import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S131

/-! Forest segment 131 occupies addresses 268288 to 270335 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S131
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 268288 270336 Forest.Seg.S131.here :=
  interval Forest.Seg.S131.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S131
