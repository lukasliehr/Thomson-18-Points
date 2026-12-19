import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S037

/-! Forest segment 37 occupies addresses 75776 to 77823 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S037
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 75776 77824 Forest.Seg.S037.here :=
  interval Forest.Seg.S037.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S037
