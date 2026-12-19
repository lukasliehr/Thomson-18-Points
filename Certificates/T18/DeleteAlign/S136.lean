import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S136

/-! Forest segment 136 occupies addresses 278528 to 280575 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S136
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 278528 280576 Forest.Seg.S136.here :=
  interval Forest.Seg.S136.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S136
