import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S188

/-! Forest segment 188 occupies addresses 385024 to 387071 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S188
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 385024 387072 Forest.Seg.S188.here :=
  interval Forest.Seg.S188.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S188
