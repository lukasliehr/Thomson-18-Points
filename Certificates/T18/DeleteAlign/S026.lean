import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S026

/-! Forest segment 26 occupies addresses 53248 to 55295 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S026
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 53248 55296 Forest.Seg.S026.here :=
  interval Forest.Seg.S026.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S026
