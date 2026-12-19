import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S106

/-! Forest segment 106 occupies addresses 217088 to 219135 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S106
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 217088 219136 Forest.Seg.S106.here :=
  interval Forest.Seg.S106.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S106
