import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S099

/-! Forest segment 99 occupies addresses 202752 to 204799 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S099
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 202752 204800 Forest.Seg.S099.here :=
  interval Forest.Seg.S099.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S099
