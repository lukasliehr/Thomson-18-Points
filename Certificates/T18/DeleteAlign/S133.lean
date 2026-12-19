import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S133

/-! Forest segment 133 occupies addresses 272384 to 274431 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S133
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 272384 274432 Forest.Seg.S133.here :=
  interval Forest.Seg.S133.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S133
