import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S161

/-! Forest segment 161 occupies addresses 329728 to 331775 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S161
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 329728 331776 Forest.Seg.S161.here :=
  interval Forest.Seg.S161.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S161
