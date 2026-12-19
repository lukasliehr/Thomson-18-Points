import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S125

/-! Forest segment 125 occupies addresses 256000 to 258047 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S125
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 256000 258048 Forest.Seg.S125.here :=
  interval Forest.Seg.S125.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S125
