import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S027

/-! Forest segment 27 occupies addresses 55296 to 57343 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S027
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 55296 57344 Forest.Seg.S027.here :=
  interval Forest.Seg.S027.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S027
