import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S086

/-! Forest segment 86 occupies addresses 176128 to 178175 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S086
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 176128 178176 Forest.Seg.S086.here :=
  interval Forest.Seg.S086.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S086
