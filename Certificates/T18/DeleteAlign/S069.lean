import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S069

/-! Forest segment 69 occupies addresses 141312 to 143359 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S069
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 141312 143360 Forest.Seg.S069.here :=
  interval Forest.Seg.S069.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S069
