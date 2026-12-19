import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S030

/-! Forest segment 30 occupies addresses 61440 to 63487 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S030
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 61440 63488 Forest.Seg.S030.here :=
  interval Forest.Seg.S030.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S030
