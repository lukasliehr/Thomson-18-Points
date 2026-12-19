import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S134

/-! Forest segment 134 occupies addresses 274432 to 276479 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S134
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 274432 276480 Forest.Seg.S134.here :=
  interval Forest.Seg.S134.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S134
