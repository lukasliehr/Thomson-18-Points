import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S091

/-! Forest segment 91 occupies addresses 186368 to 188415 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S091
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 186368 188416 Forest.Seg.S091.here :=
  interval Forest.Seg.S091.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S091
