import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S184

/-! Forest segment 184 occupies addresses 376832 to 378879 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S184
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 376832 378880 Forest.Seg.S184.here :=
  interval Forest.Seg.S184.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S184
