import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S080

/-! Forest segment 80 occupies addresses 163840 to 165887 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S080
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 163840 165888 Forest.Seg.S080.here :=
  interval Forest.Seg.S080.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S080
