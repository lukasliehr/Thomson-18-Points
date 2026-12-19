import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S056

/-! Forest segment 56 occupies addresses 114688 to 116735 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S056
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 114688 116736 Forest.Seg.S056.here :=
  interval Forest.Seg.S056.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S056
