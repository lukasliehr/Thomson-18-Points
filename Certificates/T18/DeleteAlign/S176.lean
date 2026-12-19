import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S176

/-! Forest segment 176 occupies addresses 360448 to 362495 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S176
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 360448 362496 Forest.Seg.S176.here :=
  interval Forest.Seg.S176.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S176
