import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S168

/-! Forest segment 168 occupies addresses 344064 to 346111 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S168
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 344064 346112 Forest.Seg.S168.here :=
  interval Forest.Seg.S168.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S168
