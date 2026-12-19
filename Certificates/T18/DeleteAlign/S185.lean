import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S185

/-! Forest segment 185 occupies addresses 378880 to 380927 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S185
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 378880 380928 Forest.Seg.S185.here :=
  interval Forest.Seg.S185.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S185
