import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S169

/-! Forest segment 169 occupies addresses 346112 to 348159 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S169
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 346112 348160 Forest.Seg.S169.here :=
  interval Forest.Seg.S169.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S169
