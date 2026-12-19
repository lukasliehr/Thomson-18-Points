import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S092

/-! Forest segment 92 occupies addresses 188416 to 190463 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S092
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 188416 190464 Forest.Seg.S092.here :=
  interval Forest.Seg.S092.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S092
