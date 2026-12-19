import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S200

/-! Forest segment 200 occupies addresses 409600 to 411647 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S200
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 409600 411648 Forest.Seg.S200.here :=
  interval Forest.Seg.S200.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S200
