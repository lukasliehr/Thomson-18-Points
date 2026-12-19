import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S120

/-! Forest segment 120 occupies addresses 245760 to 247807 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S120
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 245760 247808 Forest.Seg.S120.here :=
  interval Forest.Seg.S120.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S120
