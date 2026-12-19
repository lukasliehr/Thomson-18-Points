import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S000

/-! Forest segment 0 occupies addresses 0 to 2047 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S000
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 0 2048 Forest.Seg.S000.here :=
  interval Forest.Seg.S000.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S000
