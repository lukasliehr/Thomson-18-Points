import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S076

/-! Forest segment 76 occupies addresses 155648 to 157695 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S076
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 155648 157696 Forest.Seg.S076.here :=
  interval Forest.Seg.S076.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S076
