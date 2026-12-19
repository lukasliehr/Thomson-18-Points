import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S182

/-! Forest segment 182 occupies addresses 372736 to 374783 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S182
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 372736 374784 Forest.Seg.S182.here :=
  interval Forest.Seg.S182.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S182
