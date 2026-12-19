import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S009

/-! Forest segment 9 occupies addresses 18432 to 20479 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S009
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 18432 20480 Forest.Seg.S009.here :=
  interval Forest.Seg.S009.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S009
