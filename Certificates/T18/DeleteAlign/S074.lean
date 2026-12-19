import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S074

/-! Forest segment 74 occupies addresses 151552 to 153599 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S074
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 151552 153600 Forest.Seg.S074.here :=
  interval Forest.Seg.S074.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S074
