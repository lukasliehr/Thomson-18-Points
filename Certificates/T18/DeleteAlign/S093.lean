import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S093

/-! Forest segment 93 occupies addresses 190464 to 192511 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S093
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 190464 192512 Forest.Seg.S093.here :=
  interval Forest.Seg.S093.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S093
