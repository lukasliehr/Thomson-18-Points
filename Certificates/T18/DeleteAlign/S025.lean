import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S025

/-! Forest segment 25 occupies addresses 51200 to 53247 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S025
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 51200 53248 Forest.Seg.S025.here :=
  interval Forest.Seg.S025.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S025
