import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S109

/-! Forest segment 109 occupies addresses 223232 to 225279 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S109
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 223232 225280 Forest.Seg.S109.here :=
  interval Forest.Seg.S109.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S109
