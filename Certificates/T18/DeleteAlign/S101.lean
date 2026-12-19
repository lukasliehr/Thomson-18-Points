import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S101

/-! Forest segment 101 occupies addresses 206848 to 208895 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S101
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 206848 208896 Forest.Seg.S101.here :=
  interval Forest.Seg.S101.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S101
