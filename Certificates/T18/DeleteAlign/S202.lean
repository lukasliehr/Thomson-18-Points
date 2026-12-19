import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S202

/-! Forest segment 202 occupies addresses 413696 to 415743 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S202
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 413696 415744 Forest.Seg.S202.here :=
  interval Forest.Seg.S202.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S202
