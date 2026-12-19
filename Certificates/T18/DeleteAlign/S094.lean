import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S094

/-! Forest segment 94 occupies addresses 192512 to 194559 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S094
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 192512 194560 Forest.Seg.S094.here :=
  interval Forest.Seg.S094.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S094
