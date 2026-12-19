import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S058

/-! Forest segment 58 occupies addresses 118784 to 120831 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S058
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 118784 120832 Forest.Seg.S058.here :=
  interval Forest.Seg.S058.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S058
