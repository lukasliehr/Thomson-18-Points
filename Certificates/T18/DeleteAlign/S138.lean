import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S138

/-! Forest segment 138 occupies addresses 282624 to 284671 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S138
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 282624 284672 Forest.Seg.S138.here :=
  interval Forest.Seg.S138.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S138
