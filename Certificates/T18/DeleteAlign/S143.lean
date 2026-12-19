import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S143

/-! Forest segment 143 occupies addresses 292864 to 294911 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S143
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 292864 294912 Forest.Seg.S143.here :=
  interval Forest.Seg.S143.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S143
