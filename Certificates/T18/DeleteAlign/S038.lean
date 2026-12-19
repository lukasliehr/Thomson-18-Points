import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S038

/-! Forest segment 38 occupies addresses 77824 to 79871 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S038
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 77824 79872 Forest.Seg.S038.here :=
  interval Forest.Seg.S038.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S038
