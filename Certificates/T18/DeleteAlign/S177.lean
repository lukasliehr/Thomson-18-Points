import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S177

/-! Forest segment 177 occupies addresses 362496 to 364543 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S177
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 362496 364544 Forest.Seg.S177.here :=
  interval Forest.Seg.S177.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S177
