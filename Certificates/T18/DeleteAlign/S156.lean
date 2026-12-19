import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S156

/-! Forest segment 156 occupies addresses 319488 to 321535 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S156
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 319488 321536 Forest.Seg.S156.here :=
  interval Forest.Seg.S156.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S156
