import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S193

/-! Forest segment 193 occupies addresses 395264 to 397311 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S193
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 395264 397312 Forest.Seg.S193.here :=
  interval Forest.Seg.S193.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S193
