import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S103

/-! Forest segment 103 occupies addresses 210944 to 212991 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S103
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 210944 212992 Forest.Seg.S103.here :=
  interval Forest.Seg.S103.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S103
