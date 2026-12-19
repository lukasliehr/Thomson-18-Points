import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S107

/-! Forest segment 107 occupies addresses 219136 to 221183 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S107
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 219136 221184 Forest.Seg.S107.here :=
  interval Forest.Seg.S107.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S107
