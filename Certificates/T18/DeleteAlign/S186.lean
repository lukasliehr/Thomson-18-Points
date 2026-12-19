import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S186

/-! Forest segment 186 occupies addresses 380928 to 382975 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S186
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 380928 382976 Forest.Seg.S186.here :=
  interval Forest.Seg.S186.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S186
