import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S114

/-! Forest segment 114 occupies addresses 233472 to 235519 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S114
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 233472 235520 Forest.Seg.S114.here :=
  interval Forest.Seg.S114.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S114
