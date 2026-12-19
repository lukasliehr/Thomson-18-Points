import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S205

/-! Forest segment 205 occupies addresses 419840 to 421567 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S205
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 419840 421568 Forest.Seg.S205.here :=
  interval Forest.Seg.S205.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S205
