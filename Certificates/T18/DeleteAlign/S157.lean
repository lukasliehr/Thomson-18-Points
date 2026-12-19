import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S157

/-! Forest segment 157 occupies addresses 321536 to 323583 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S157
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 321536 323584 Forest.Seg.S157.here :=
  interval Forest.Seg.S157.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S157
