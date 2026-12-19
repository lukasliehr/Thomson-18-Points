import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S171

/-! Forest segment 171 occupies addresses 350208 to 352255 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S171
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 350208 352256 Forest.Seg.S171.here :=
  interval Forest.Seg.S171.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S171
