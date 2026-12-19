import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S071

/-! Forest segment 71 occupies addresses 145408 to 147455 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S071
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 145408 147456 Forest.Seg.S071.here :=
  interval Forest.Seg.S071.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S071
