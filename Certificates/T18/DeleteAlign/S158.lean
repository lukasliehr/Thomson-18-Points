import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S158

/-! Forest segment 158 occupies addresses 323584 to 325631 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S158
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 323584 325632 Forest.Seg.S158.here :=
  interval Forest.Seg.S158.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S158
