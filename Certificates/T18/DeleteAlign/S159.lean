import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S159

/-! Forest segment 159 occupies addresses 325632 to 327679 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S159
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 325632 327680 Forest.Seg.S159.here :=
  interval Forest.Seg.S159.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S159
