import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S045

/-! Forest segment 45 occupies addresses 92160 to 94207 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S045
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 92160 94208 Forest.Seg.S045.here :=
  interval Forest.Seg.S045.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S045
