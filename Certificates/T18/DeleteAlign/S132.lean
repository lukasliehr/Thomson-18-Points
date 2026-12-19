import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S132

/-! Forest segment 132 occupies addresses 270336 to 272383 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S132
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 270336 272384 Forest.Seg.S132.here :=
  interval Forest.Seg.S132.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S132
