import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S090

/-! Forest segment 90 occupies addresses 184320 to 186367 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S090
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 184320 186368 Forest.Seg.S090.here :=
  interval Forest.Seg.S090.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S090
