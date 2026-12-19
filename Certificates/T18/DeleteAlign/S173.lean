import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S173

/-! Forest segment 173 occupies addresses 354304 to 356351 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S173
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 354304 356352 Forest.Seg.S173.here :=
  interval Forest.Seg.S173.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S173
